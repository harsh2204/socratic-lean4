import { readdirSync, readFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { COURSE_LENGTH, formatEstimatedHours, parseWeekFile, type WeekFile } from '../src/content/schema.ts'
import { leanWebUrl, parseLeanWebHash } from '../src/lib/leanWeb.ts'
import { applyDiagnostic, applyEffect, emptyEvidence, masteryLevel } from '../src/lib/mastery.ts'
import { initialSession, reduceSession } from '../src/lib/practice.ts'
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

const weeks: WeekFile[] = []
for (const relativePath of weekFiles()) {
  const parsed = parseWeekFile(JSON.parse(read(relativePath)) as unknown, relativePath)
  if (!parsed.ok) {
    failures.push(parsed.message)
    continue
  }
  weeks.push(parsed.week)
  const hoursLabel = formatEstimatedHours(parsed.week.estimatedHours)
  check(
    hoursLabel.endsWith(' hrs') && !hoursLabel.includes('hours'),
    `${relativePath} estimatedHours displays as "${hoursLabel}"`,
  )
  for (const lesson of parsed.week.lessons) {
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
    if (exercise && !mentionsSorry(exercise)) {
      failures.push(`${lesson.exercisePath} has no sorry stub`)
    }
    if (solution && mentionsSorry(solution)) {
      failures.push(`${lesson.solutionPath} contains sorry`)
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

check(parseRoute('#/week/2') .name === 'week', 'week route')
check(parseRoute('#/week/2/lesson/lesson01').name === 'lesson', 'lesson route')
check(hrefFor({ name: 'exercise', weekNumber: 1, lessonId: 'lesson01' }) === '#/week/1/exercise/lesson01', 'exercise href')
check(parseProgress({ version: 1, evidence: {}, completedExercises: [], diagnostics: {}, lessons: {} }) !== null, 'progress parse')
check(parseProgress({ version: 2 }) === null, 'a future progress version is rejected')

if (failures.length > 0) {
  for (const failure of failures) {
    console.error(failure)
  }
  process.exit(1)
}

console.log(`content check: ${weeks.length} week file(s), Lean Web links round-trip, mastery rules hold`)
