import { readdirSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { COURSE_LENGTH, formatEstimatedHours, parseWeekFile, type WeekFile } from '../src/content/schema.ts'
import { leanWebUrl, parseLeanWebHash } from '../src/lib/leanWeb.ts'
import { applyDiagnostic, applyEffect, emptyEvidence, masteryLevel } from '../src/lib/mastery.ts'
import { choiceOrder, initialSession, reduceSession, resumeReview } from '../src/lib/practice.ts'
import { parseProgress } from '../src/lib/progress.ts'
import { hrefFor, parseRoute } from '../src/lib/route.ts'

const root = join(dirname(fileURLToPath(import.meta.url)), '..', '..')
const failures: string[] = []

function check(condition: boolean, message: string): void {
  if (!condition) {
    failures.push(message)
  }
}

function read(path: string): string {
  return readFileSync(join(root, path), 'utf8')
}

function weekFiles(): string[] {
  const directory = join(root, 'content')
  return readdirSync(directory)
    .filter((name) => /^week\d+\.json$/.test(name))
    .sort()
    .map((name) => join('content', name))
}

function hintTiers(markdown: string): Map<string, Set<number>> {
  const tiers = new Map<string, Set<number>>()
  let current: string | null = null
  for (const line of markdown.split('\n')) {
    const heading = /^##\s+(\S+)/.exec(line)
    if (heading?.[1]) {
      current = heading[1]
      tiers.set(current, new Set())
      continue
    }
    const hint = /^###\s+Hint\s+([123])\b/.exec(line)
    if (hint?.[1] && current) {
      tiers.get(current)?.add(Number(hint[1]))
    }
  }
  return tiers
}

function exerciseIds(source: string): string[] {
  return [...source.matchAll(/^-- exercise:\s*(\S+)/gm)].map((match) => match[1] ?? '')
}

/** Drop `--` and nested `/- -/` comments so prose can name `sorry` without failing the key check. */
function stripLeanComments(source: string): string {
  let result = ''
  let index = 0
  while (index < source.length) {
    if (source.startsWith('--', index)) {
      const newline = source.indexOf('\n', index)
      index = newline === -1 ? source.length : newline
      continue
    }
    if (source.startsWith('/-', index)) {
      let depth = 1
      index += 2
      while (index < source.length && depth > 0) {
        if (source.startsWith('/-', index)) {
          depth += 1
          index += 2
          continue
        }
        if (source.startsWith('-/', index)) {
          depth -= 1
          index += 2
          continue
        }
        index += 1
      }
      continue
    }
    result += source[index]
    index += 1
  }
  return result
}

function mentionsSorry(source: string): boolean {
  return /\bsorry\b/.test(stripLeanComments(source))
}

// Compare the course's named theorem headers. Lean in CI checks elaboration and proofs.
function theoremHeaders(source: string): string[] {
  return [...stripLeanComments(source).matchAll(/^theorem\s+([\s\S]*?)(?=\s*:=|\n\s*\|)/gm)]
    .map((match) => match[1].replace(/\s+/g, ' '))
    .sort()
}

const weeks: WeekFile[] = []
const skills = new Set<string>()
const taught = new Set<string>()
const reviewed = new Set<string>()
const exercisePaths = new Set<string>()
const solutionPaths = new Set<string>()
let decoderCount = 0
for (const relativePath of weekFiles()) {
  const parsed = parseWeekFile(JSON.parse(read(relativePath)) as unknown, relativePath)
  if (!parsed.ok) {
    failures.push(parsed.message)
    continue
  }
  const week = parsed.week
  check(relativePath === join('content', `${week.id}.json`), `${relativePath} should be named ${week.id}.json`)
  weeks.push(week)
  for (const skill of week.subskills) {
    check(!skills.has(skill.id), `${relativePath} reuses skill ${skill.id}`)
    skills.add(skill.id)
  }
  const questions = [...week.diagnostic, ...week.lessons.flatMap((l) => [...l.socraticPrompts, ...l.spacedReview])]
  for (const question of questions) {
    const order = choiceOrder(question.id, question.options)
    check(new Set(order).size === question.options.length && order.includes(question.correctIndex),
      `${question.id} has an invalid display order`)
  }
  const hoursLabel = formatEstimatedHours(parsed.week.estimatedHours)
  check(
    hoursLabel.endsWith(' hrs') && !hoursLabel.includes('hours'),
    `${relativePath} estimatedHours displays as "${hoursLabel}"`,
  )
  for (const [index, lesson] of week.lessons.entries()) {
    const where = `${relativePath} lesson ${lesson.id}`
    check(lesson.number === index + 1, `${where} is out of sequence`)
    const route = { name: 'lesson', weekNumber: week.weekNumber, lessonId: lesson.id } as const
    check(parseRoute(hrefFor(route)).name === 'lesson', `${where} has an invalid route`)
    decoderCount += lesson.explainer.decoder.length
    for (const prompt of lesson.socraticPrompts) taught.add(prompt.subskillId)
    for (const review of lesson.spacedReview) {
      check(taught.has(review.fromSubskillId), `${where} review ${review.id} names an unknown or untaught skill ${review.fromSubskillId}`)
      reviewed.add(review.fromSubskillId)
    }
    check(!exercisePaths.has(lesson.exercisePath), `${where} reuses ${lesson.exercisePath}`)
    exercisePaths.add(lesson.exercisePath)
    solutionPaths.add(lesson.solutionPath)
    let exercise = ''
    let solution = ''
    try {
      exercise = read(lesson.exercisePath)
    } catch {
      failures.push(`${lesson.exercisePath} is missing`)
    }
    try {
      solution = read(lesson.solutionPath)
    } catch {
      failures.push(`${lesson.solutionPath} is missing`)
    }
    check(solution.trim().length > 0, `${lesson.solutionPath} is empty`)
    if (!mentionsSorry(exercise)) {
      failures.push(`${lesson.exercisePath} has no sorry stub`)
    }
    if (solution && (mentionsSorry(solution) || /\b(?:admit|sorryAx)\b/.test(stripLeanComments(solution)))) {
      failures.push(`${lesson.solutionPath} contains sorry`)
    }
    if (exercise && solution) {
      check(JSON.stringify(theoremHeaders(exercise)) === JSON.stringify(theoremHeaders(solution)),
        `${where} has differing exercise and solution theorem statements`)
      check(!/^\s*import\s+(?:Exercises|Solutions)\b/m.test(stripLeanComments(exercise)),
        `${lesson.exercisePath} imports a course file and cannot run alone`)
    }
    if (exercise) {
      const url = leanWebUrl(exercise)
      const hash = url.slice(url.indexOf('#'))
      const decoded = parseLeanWebHash(hash).code
      check(decoded === exercise, `${lesson.exercisePath} does not round-trip through the Lean 4 Web hash`)
      const hintsPath = lesson.exercisePath.replace(/[^/]+$/, 'Hints.md')
      try {
        const manual = hintTiers(read(hintsPath))
        for (const stubId of exerciseIds(exercise)) {
          const levels = manual.get(stubId)
          check(levels?.has(1) === true && levels.has(2) && levels.has(3), `${hintsPath} is missing a 3-step ladder for ${stubId}`)
        }
      } catch {
        const stubs = exerciseIds(exercise)
        if (stubs.length > 0) {
          failures.push(`${hintsPath} is missing, and ${lesson.exercisePath} names ${stubs.length} exercise stub(s)`)
        }
      }
    }
  }
}

for (const id of skills) {
  check(taught.has(id), `No practice prompt scores ${id}`)
  check(reviewed.has(id), `No review scores ${id}`)
}
for (const [folder, paths] of [['Exercises', exercisePaths], ['Solutions', solutionPaths]] as const) {
  for (const file of readdirSync(join(root, folder), { recursive: true })) {
    const path = `${folder}/${file.replaceAll('\\', '/')}`
    if (path.endsWith('.lean')) check(paths.has(path), `${path} is absent from the course`)
  }
}

// Exercise the same runtime parser used by the site, including failures deep in a card.
const sample = weeks[0]
if (sample) {
  function reject(change: (week: WeekFile) => void, field: string) {
    const invalid = structuredClone(sample)
    change(invalid)
    const result = parseWeekFile(invalid, 'probe')
    check(!result.ok && result.message.includes(field), `Expected a validation error for ${field}`)
  }
  reject(w => { w.plainEnglish = ' ' }, 'plainEnglish')
  for (const field of ['intuition', 'analogy', 'trap'] as const) {
    reject(w => { w.lessons[0].explainer[field] = '' }, field)
  }
  reject(w => { w.lessons[0].explainer.decoder = [] }, 'decoder')
  reject(w => { w.lessons[0].explainer.decoder[0].term = '' }, 'term')
  reject(w => { w.lessons[0].explainer.decoder[0].meaning = ' ' }, 'meaning')
  reject(w => { w.lessons[0].socraticPrompts[0].subskillId = 'missing' }, 'subskillId')
}

check(weeks.some((week) => week.id === 'week01'), 'content/week01.json did not load')
check(weeks.length === COURSE_LENGTH, `expected ${COURSE_LENGTH} week files, loaded ${weeks.length}`)
check(formatEstimatedHours(5) === '5 hrs', 'a numeric estimate should display as "5 hrs"')
check(formatEstimatedHours('4–6 hours') === '4–6 hrs', 'a range estimate should display as "4–6 hrs"')
check(formatEstimatedHours('6–8 hrs') === '6–8 hrs', 'an estimate that already says hrs should stay "6–8 hrs"')
check(!mentionsSorry('/- `decreasing_by sorry` hides the loop. -/\ntheorem done : True := trivial\n'), 'a comment may name sorry')
check(mentionsSorry('theorem done : True := sorry\n'), 'a sorry tactic is still rejected')

const probe = 'theorem t : 1 = 1 := rfl\n-- a = b & c'
const probeUrl = leanWebUrl(probe)
check(parseLeanWebHash(probeUrl.slice(probeUrl.indexOf('#'))).code === probe, 'lean web hash escaped poorly')

const fresh = emptyEvidence()
check(masteryLevel(fresh) === 0, 'empty evidence should be level 0')
check(masteryLevel(applyDiagnostic(fresh, true)) === 2, 'a right diagnostic should reach level 2')
let practiced = applyDiagnostic(fresh, true)
const clean: typeof practiced = practiced
for (let count = 0; count < 3; count += 1) {
  practiced = applyEffect(practiced, { kind: 'clean', defended: count === 2, edge: count === 2, review: 'na' })
}
practiced = applyEffect(practiced, { kind: 'clean', defended: false, edge: false, review: 'pass' })
check(masteryLevel(practiced) === 5, `expected level 5, got ${masteryLevel(practiced)}`)
check(masteryLevel(clean) === 2, 'diagnostic evidence was mutated')

let session = initialSession()
let step = reduceSession(session, { type: 'submit', correct: false }, { role: 'teach', hasDevil: true })
check(step.effect === null && step.session.phase === 'feedback', 'a wrong answer should not score')
session = step.session
step = reduceSession(session, { type: 'submit', correct: true }, { role: 'teach', hasDevil: true })
check(step.session.phase === 'devil' && step.effect === null, 'a right answer with an objection should wait')
step = reduceSession(step.session, { type: 'submitDevil', correct: true }, { role: 'teach', hasDevil: true })
check(step.effect?.kind === 'hinted' && step.effect.defended === true, 'a second-try answer is not a clean solve')

session = initialSession()
step = reduceSession(session, { type: 'submit', correct: true }, { role: 'edge', hasDevil: true })
step = reduceSession(step.session, { type: 'submitDevil', correct: true }, { role: 'edge', hasDevil: true })
check(step.effect?.kind === 'clean' && step.effect.defended === true && step.effect.edge === true, 'a defended edge is a clean solve')

const previousFinish = { ...initialSession(), phase: 'resolved' as const, index: 6 }
const extraId = 'w6-l3-recall-64'
check(resumeReview(previousFinish, extraId).phase === 'ask', 'new reviews must not reveal their answer to returning learners')
check(resumeReview({ ...previousFinish, reviewId: extraId }, extraId).phase === 'resolved', 'answered reviews should stay resolved')
const needsHelp = reduceSession({ ...initialSession(), phase: 'devil', mainClean: true },
  { type: 'submitDevil', correct: false }, { role: 'teach', hasDevil: true })
check(needsHelp.session.phase === 'resolved' && needsHelp.effect?.kind === 'hinted' && !needsHelp.effect.defended,
  'asking for help on a defense should show the explanation without clean credit')
check(parseRoute('#/week/2').name === 'week', 'week route')
check(parseRoute('#/week/2/lesson/lesson01').name === 'lesson', 'lesson route')
check(hrefFor({ name: 'exercise', weekNumber: 1, lessonId: 'lesson01' }) === '#/week/1/exercise/lesson01', 'exercise href')
check(parseProgress({ version: 1, evidence: {}, completedExercises: [], diagnostics: {}, lessons: {} }) !== null, 'progress parse')
check(parseProgress({ version: 1, evidence: {}, completedExercises: [], diagnostics: {},
  lessons: { bad: { ...initialSession(), index: -1 } } }) === null, 'reject negative session indices')
check(parseProgress({ version: 2 }) === null, 'a future progress version is rejected')

if (failures.length > 0) {
  for (const failure of failures) {
    console.error(failure)
  }
  process.exit(1)
}

console.log(`content check: ${weeks.length} week file(s), ${exercisePaths.size} explainers, ${decoderCount} decoder entries, ${skills.size} skills, Lean Web links round-trip, mastery rules hold`)
