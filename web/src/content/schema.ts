export const COURSE_LENGTH = 6

export const PROMPT_TYPES = ['predict', 'spot-the-flaw', 'counterexample', 'explain-why'] as const
export const DIFFICULTIES = ['easy', 'medium', 'hard'] as const
export const HINT_LEVELS = [1, 2, 3] as const

export type PromptType = (typeof PROMPT_TYPES)[number]
export type Difficulty = (typeof DIFFICULTIES)[number]
export type HintLevel = (typeof HINT_LEVELS)[number]

export type Subskill = {
  id: string
  name: string
  description: string
}

export type ChoiceQuestion = {
  id: string
  prompt: string
  codeSnippet?: string
  options: string[]
  correctIndex: number
  explanation: string
}

export type DiagnosticQuestion = ChoiceQuestion & {
  subskillId: string
  difficulty: Difficulty
}

export type SocraticPrompt = ChoiceQuestion & {
  subskillId: string
  type: PromptType
  devilsAdvocate: string
  wrongHint: string
}

export type Hint = {
  level: HintLevel
  text: string
}

export type SpacedReview = ChoiceQuestion & {
  fromSubskillId: string
}

export type DecoderEntry = { term: string; meaning: string }

export type Explainer = {
  intuition: string
  analogy: string
  trap: string
  decoder: DecoderEntry[]
}

export type Lesson = {
  explainer: Explainer
  id: string
  number: number
  title: string
  subskillIds: string[]
  exercisePath: string
  solutionPath: string
  summary: string
  socraticPrompts: SocraticPrompt[]
  hints: Hint[]
  spacedReview: SpacedReview[]
}

/** An integer (`8`) or a phrase such as `"4–6 hours"`. */
export type EstimatedHours = number | string

export type WeekFile = {
  plainEnglish: string
  weekNumber: number
  id: string
  title: string
  subtitle: string
  storyArc: string
  estimatedHours: EstimatedHours
  subskills: Subskill[]
  diagnostic: DiagnosticQuestion[]
  lessons: Lesson[]
}

export type RoadmapWeek = {
  weekNumber: number
  id: string
  title: string
  subtitle: string
  storyArc: string
  estimatedHours: number
}

export const ROADMAP: readonly RoadmapWeek[] = [
  {
    weekNumber: 1,
    id: 'week01',
    title: 'Types as Specs',
    subtitle: 'The reflexes, before the machine exists',
    storyArc:
      'MiniVM is not built yet. You practice the moves its proofs will use: read a type as a spec, treat a proof as a program, rewrite until a goal is reflexive, and kill a false claim with one input.',
    estimatedHours: 8,
  },
  {
    weekNumber: 2,
    id: 'week02',
    title: 'Induction and Automation',
    subtitle: 'The instruction stream, proved in bulk',
    storyArc:
      'MiniVM programs are lists of instructions. Induction is how a property of one step becomes a property of the whole stream, and the automations (decide, omega, grind) are how those proofs stay short.',
    estimatedHours: 8,
  },
  {
    weekNumber: 3,
    id: 'week03',
    title: 'Verified Structures',
    subtitle: 'Operand stack, code buffer, maps',
    storyArc:
      'The machine needs data it cannot misuse: a stack whose pops are total, a finite code buffer indexed by Fin, and maps for labels. The types carry the bounds.',
    estimatedHours: 8,
  },
  {
    weekNumber: 4,
    id: 'week04',
    title: 'The Machine',
    subtitle: 'State, a calling protocol, bitvector words',
    storyArc:
      'MiniVM becomes a state machine. You specify the bytecode protocol, the word size as bitvectors, and the transitions a single instruction is allowed to take. bv_decide discharges the word arithmetic.',
    estimatedHours: 9,
  },
  {
    weekNumber: 5,
    id: 'week05',
    title: 'The Interpreter',
    subtitle: 'Imperative code with a proof of termination',
    storyArc:
      'The interpreter is ordinary imperative Lean: do-notation, mutable state, and a vcgen proof that the loop matches the transition system. termination_by is part of the spec.',
    estimatedHours: 9,
  },
  {
    weekNumber: 6,
    id: 'week06',
    title: 'The Compiler Pass',
    subtitle: 'A proved lowering into MiniVM bytecode',
    storyArc:
      'A small source language lowers into MiniVM. The pass is a program, and the theorem says every source evaluation agrees with the bytecode the pass emits. A custom tactic closes the repetitive cases. This is the ship.',
    estimatedHours: 10,
  },
]

const MIN_ESTIMATED_HOURS = 1
const MAX_ESTIMATED_HOURS = 40
const TRAILING_HOUR_UNIT = /\s*(?:hours?|hrs?)$/i

export function formatEstimatedHours(value: EstimatedHours): string {
  if (typeof value === 'number') {
    return `${value} hrs`
  }
  const trimmed = value.trim().replace(/\s+/g, ' ')
  const withoutUnit = trimmed.replace(TRAILING_HOUR_UNIT, '').trim()
  if (withoutUnit === '') {
    return trimmed
  }
  return `${withoutUnit} hrs`
}

export function weekIdFor(weekNumber: number): string {
  return `week${String(weekNumber).padStart(2, '0')}`
}

export function roadmapWeek(weekNumber: number): RoadmapWeek | undefined {
  return ROADMAP.find((week) => week.weekNumber === weekNumber)
}

type ParseResult = { ok: true; week: WeekFile } | { ok: false; message: string }

function isDifficulty(value: unknown): value is Difficulty {
  return value === 'easy' || value === 'medium' || value === 'hard'
}

function isPromptType(value: unknown): value is PromptType {
  return value === 'predict' || value === 'spot-the-flaw' || value === 'counterexample' || value === 'explain-why'
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === 'object' && value !== null && !Array.isArray(value)
}

function takeString(record: Record<string, unknown>, key: string, where: string): { error: string } | { value: string } {
  const value = record[key]
  if (typeof value !== 'string' || value.trim() === '') {
    return { error: `${where}.${key} must be a non-empty string` }
  }
  return { value }
}

function takeOptionalString(
  record: Record<string, unknown>,
  key: string,
  where: string,
): { error: string } | { value: string | undefined } {
  if (!(key in record) || record[key] === undefined) {
    return { value: undefined }
  }
  const value = record[key]
  if (typeof value !== 'string' || value.trim() === '') {
    return { error: `${where}.${key} must be a non-empty string when present` }
  }
  return { value }
}

function takeNumber(record: Record<string, unknown>, key: string, where: string): { error: string } | { value: number } {
  const value = record[key]
  if (typeof value !== 'number' || !Number.isInteger(value)) {
    return { error: `${where}.${key} must be an integer` }
  }
  return { value }
}

function takeEstimatedHours(
  record: Record<string, unknown>,
  where: string,
): { error: string } | { value: EstimatedHours } {
  const value = record.estimatedHours
  if (typeof value === 'number') {
    if (!Number.isInteger(value) || value < MIN_ESTIMATED_HOURS || value > MAX_ESTIMATED_HOURS) {
      return { error: `${where}.estimatedHours must be an integer from ${MIN_ESTIMATED_HOURS} to ${MAX_ESTIMATED_HOURS}` }
    }
    return { value }
  }
  if (typeof value === 'string' && value.trim() !== '') {
    return { value: value.trim() }
  }
  return { error: `${where}.estimatedHours must be an integer or a non-empty string` }
}

function takeStringArray(record: Record<string, unknown>, key: string, where: string): { error: string } | { value: string[] } {
  const value = record[key]
  if (!Array.isArray(value) || value.length === 0 || value.some((item) => typeof item !== 'string' || item.trim() === '')) {
    return { error: `${where}.${key} must be a non-empty array of strings` }
  }
  return { value }
}

function takeChoice(record: Record<string, unknown>, where: string): { error: string } | { value: ChoiceQuestion } {
  const id = takeString(record, 'id', where)
  if ('error' in id) return id
  const prompt = takeString(record, 'prompt', where)
  if ('error' in prompt) return prompt
  const codeSnippet = takeOptionalString(record, 'codeSnippet', where)
  if ('error' in codeSnippet) return codeSnippet
  const options = takeStringArray(record, 'options', where)
  if ('error' in options) return options
  if (options.value.length < 2 || new Set(options.value.map((s) => s.trim())).size !== options.value.length) {
    return { error: `${where}.options must have at least two distinct choices and no duplicates` }
  }
  const correctIndex = takeNumber(record, 'correctIndex', where)
  if ('error' in correctIndex) return correctIndex
  if (correctIndex.value < 0 || correctIndex.value >= options.value.length) {
    return { error: `${where}.correctIndex is outside options` }
  }
  const explanation = takeString(record, 'explanation', where)
  if ('error' in explanation) return explanation
  return {
    value: {
      id: id.value,
      prompt: prompt.value,
      ...(codeSnippet.value !== undefined ? { codeSnippet: codeSnippet.value } : {}),
      options: options.value,
      correctIndex: correctIndex.value,
      explanation: explanation.value,
    },
  }
}

function parseSubskill(value: unknown, where: string): { error: string } | { value: Subskill } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const id = takeString(value, 'id', where)
  if ('error' in id) return id
  const name = takeString(value, 'name', where)
  if ('error' in name) return name
  const description = takeString(value, 'description', where)
  if ('error' in description) return description
  return { value: { id: id.value, name: name.value, description: description.value } }
}

function parseDiagnostic(value: unknown, where: string, subskillIds: ReadonlySet<string>): { error: string } | { value: DiagnosticQuestion } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const choice = takeChoice(value, where)
  if ('error' in choice) return choice
  const subskillId = takeString(value, 'subskillId', where)
  if ('error' in subskillId) return subskillId
  if (!subskillIds.has(subskillId.value)) {
    return { error: `${where}.subskillId "${subskillId.value}" is not in subskills` }
  }
  if (!isDifficulty(value.difficulty)) {
    return { error: `${where}.difficulty must be easy, medium, or hard` }
  }
  return { value: { ...choice.value, subskillId: subskillId.value, difficulty: value.difficulty } }
}

function parsePrompt(value: unknown, where: string): { error: string } | { value: SocraticPrompt } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const choice = takeChoice(value, where)
  if ('error' in choice) return choice
  if (!isPromptType(value.type)) {
    return { error: `${where}.type must be predict, spot-the-flaw, counterexample, or explain-why` }
  }
  const subskillId = takeString(value, 'subskillId', where)
  if ('error' in subskillId) return subskillId
  const type = value.type
  const devilsAdvocate = takeString(value, 'devilsAdvocate', where)
  if ('error' in devilsAdvocate) return devilsAdvocate
  const wrongHint = takeString(value, 'wrongHint', where)
  if ('error' in wrongHint) return wrongHint
  return { value: { ...choice.value, subskillId: subskillId.value, type, devilsAdvocate: devilsAdvocate.value, wrongHint: wrongHint.value } }
}

function parseHint(value: unknown, where: string): { error: string } | { value: Hint } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const level = value.level
  if (level !== 1 && level !== 2 && level !== 3) {
    return { error: `${where}.level must be 1, 2, or 3` }
  }
  const text = takeString(value, 'text', where)
  if ('error' in text) return text
  return { value: { level, text: text.value } }
}

function parseReview(value: unknown, where: string): { error: string } | { value: SpacedReview } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const choice = takeChoice(value, where)
  if ('error' in choice) return choice
  const fromSubskillId = takeString(value, 'fromSubskillId', where)
  if ('error' in fromSubskillId) return fromSubskillId
  return { value: { ...choice.value, fromSubskillId: fromSubskillId.value } }
}

function parseExplainer(value: unknown, where: string): { error: string } | { value: Explainer } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const intuition = takeString(value, 'intuition', where)
  if ('error' in intuition) return intuition
  const analogy = takeString(value, 'analogy', where)
  if ('error' in analogy) return analogy
  const trap = takeString(value, 'trap', where)
  if ('error' in trap) return trap
  if (!Array.isArray(value.decoder) || value.decoder.length === 0) {
    return { error: `${where}.decoder must be a non-empty array` }
  }
  const decoder: DecoderEntry[] = []
  for (const [index, entry] of value.decoder.entries()) {
    const path = `${where}.decoder[${index}]`
    if (!isRecord(entry)) return { error: `${path} must be an object` }
    const term = takeString(entry, 'term', path)
    if ('error' in term) return term
    const meaning = takeString(entry, 'meaning', path)
    if ('error' in meaning) return meaning
    if (decoder.some((item) => item.term === term.value.trim())) {
      return { error: `${path}.term repeats "${term.value}"` }
    }
    decoder.push({ term: term.value.trim(), meaning: meaning.value })
  }
  return { value: { intuition: intuition.value, analogy: analogy.value, trap: trap.value, decoder } }
}

function parseLesson(value: unknown, where: string, weekNumber: number, subskillIds: ReadonlySet<string>): { error: string } | { value: Lesson } {
  if (!isRecord(value)) return { error: `${where} must be an object` }
  const id = takeString(value, 'id', where)
  if ('error' in id) return id
  const number = takeNumber(value, 'number', where)
  if ('error' in number) return number
  const title = takeString(value, 'title', where)
  if ('error' in title) return title
  const subskills = takeStringArray(value, 'subskillIds', where)
  if ('error' in subskills) return subskills
  for (const subskillId of subskills.value) {
    if (!subskillIds.has(subskillId)) {
      return { error: `${where}.subskillIds contains unknown id "${subskillId}"` }
    }
  }
  const exercisePath = takeString(value, 'exercisePath', where)
  if ('error' in exercisePath) return exercisePath
  const solutionPath = takeString(value, 'solutionPath', where)
  if ('error' in solutionPath) return solutionPath
  const weekFolder = `Week${String(weekNumber).padStart(2, '0')}`
  if (!exercisePath.value.startsWith(`Exercises/${weekFolder}/`) || !exercisePath.value.endsWith('.lean')) {
    return { error: `${where}.exercisePath must be Exercises/${weekFolder}/*.lean` }
  }
  if (!solutionPath.value.startsWith(`Solutions/${weekFolder}/`) || !solutionPath.value.endsWith('.lean')) {
    return { error: `${where}.solutionPath must be Solutions/${weekFolder}/*.lean` }
  }
  if (solutionPath.value !== exercisePath.value.replace(/^Exercises\//, 'Solutions/') ||
      !/^[A-Za-z0-9_]+\.lean$/.test(exercisePath.value.split('/').slice(2).join('/'))) {
    return { error: `${where} must name matching exercise and solution files` }
  }
  const explainer = parseExplainer(value.explainer, `${where}.explainer`)
  if ('error' in explainer) return explainer
  const summary = takeString(value, 'summary', where)
  if ('error' in summary) return summary
  if (!Array.isArray(value.socraticPrompts) || value.socraticPrompts.length === 0) {
    return { error: `${where}.socraticPrompts must be a non-empty array` }
  }
  const socraticPrompts: SocraticPrompt[] = []
  for (let index = 0; index < value.socraticPrompts.length; index += 1) {
    const parsed = parsePrompt(value.socraticPrompts[index], `${where}.socraticPrompts[${index}]`)
    if ('error' in parsed) return parsed
    if (!subskills.value.includes(parsed.value.subskillId)) {
      return { error: `${where}.socraticPrompts[${index}].subskillId must belong to the lesson` }
    }
    socraticPrompts.push(parsed.value)
  }
  if (!Array.isArray(value.hints) || value.hints.length !== 3) {
    return { error: `${where}.hints must contain exactly three levels` }
  }
  const hints: Hint[] = []
  for (let index = 0; index < value.hints.length; index += 1) {
    const parsed = parseHint(value.hints[index], `${where}.hints[${index}]`)
    if ('error' in parsed) return parsed
    hints.push(parsed.value)
  }
  const levels = new Set(hints.map((hint) => hint.level))
  if (levels.size !== 3) {
    return { error: `${where}.hints must use levels 1, 2, and 3 once each` }
  }
  if (!Array.isArray(value.spacedReview)) {
    return { error: `${where}.spacedReview must be an array` }
  }
  const spacedReview: SpacedReview[] = []
  for (let index = 0; index < value.spacedReview.length; index += 1) {
    const parsed = parseReview(value.spacedReview[index], `${where}.spacedReview[${index}]`)
    if ('error' in parsed) return parsed
    spacedReview.push(parsed.value)
  }
  return {
    value: {
      id: id.value,
      number: number.value,
      title: title.value,
      subskillIds: subskills.value,
      exercisePath: exercisePath.value,
      solutionPath: solutionPath.value,
      summary: summary.value,
      explainer: explainer.value,
      socraticPrompts,
      hints: hints.sort((left, right) => left.level - right.level),
      spacedReview,
    },
  }
}

export function parseWeekFile(value: unknown, sourceName: string): ParseResult {
  if (!isRecord(value)) {
    return { ok: false, message: `${sourceName} must be a JSON object` }
  }
  const weekNumberResult = takeNumber(value, 'weekNumber', sourceName)
  if ('error' in weekNumberResult) return { ok: false, message: weekNumberResult.error }
  const weekNumber = weekNumberResult.value
  if (weekNumber < 1 || weekNumber > COURSE_LENGTH) {
    return { ok: false, message: `${sourceName}.weekNumber must be between 1 and ${COURSE_LENGTH}` }
  }
  const idResult = takeString(value, 'id', sourceName)
  if ('error' in idResult) return { ok: false, message: idResult.error }
  const expectedId = weekIdFor(weekNumber)
  if (idResult.value !== expectedId) {
    return { ok: false, message: `${sourceName}.id must be "${expectedId}"` }
  }
  const title = takeString(value, 'title', sourceName)
  if ('error' in title) return { ok: false, message: title.error }
  const subtitle = takeString(value, 'subtitle', sourceName)
  if ('error' in subtitle) return { ok: false, message: subtitle.error }
  const plainEnglish = takeString(value, 'plainEnglish', sourceName)
  if ('error' in plainEnglish) return { ok: false, message: plainEnglish.error }
  const storyArc = takeString(value, 'storyArc', sourceName)
  if ('error' in storyArc) return { ok: false, message: storyArc.error }
  const estimatedHours = takeEstimatedHours(value, sourceName)
  if ('error' in estimatedHours) return { ok: false, message: estimatedHours.error }
  if (!Array.isArray(value.subskills) || value.subskills.length === 0) {
    return { ok: false, message: `${sourceName}.subskills must be a non-empty array` }
  }
  const subskills: Subskill[] = []
  for (let index = 0; index < value.subskills.length; index += 1) {
    const parsed = parseSubskill(value.subskills[index], `${sourceName}.subskills[${index}]`)
    if ('error' in parsed) return { ok: false, message: parsed.error }
    subskills.push(parsed.value)
  }
  const subskillIds = new Set(subskills.map((subskill) => subskill.id))
  if (subskillIds.size !== subskills.length) {
    return { ok: false, message: `${sourceName}.subskills contains a duplicate id` }
  }
  if (!Array.isArray(value.diagnostic) || value.diagnostic.length === 0) {
    return { ok: false, message: `${sourceName}.diagnostic must be a non-empty array` }
  }
  const diagnostic: DiagnosticQuestion[] = []
  for (let index = 0; index < value.diagnostic.length; index += 1) {
    const parsed = parseDiagnostic(value.diagnostic[index], `${sourceName}.diagnostic[${index}]`, subskillIds)
    if ('error' in parsed) return { ok: false, message: parsed.error }
    diagnostic.push(parsed.value)
  }
  if (!Array.isArray(value.lessons) || value.lessons.length === 0) {
    return { ok: false, message: `${sourceName}.lessons must be a non-empty array` }
  }
  const lessons: Lesson[] = []
  for (let index = 0; index < value.lessons.length; index += 1) {
    const parsed = parseLesson(value.lessons[index], `${sourceName}.lessons[${index}]`, weekNumber, subskillIds)
    if ('error' in parsed) return { ok: false, message: parsed.error }
    lessons.push(parsed.value)
  }
  const seen = new Set<string>()
  const claim = (id: string): string | null => {
    if (seen.has(id)) {
      return `${sourceName} id "${id}" is duplicated`
    }
    seen.add(id)
    return null
  }
  for (const lesson of lessons) {
    const lessonClash = claim(lesson.id)
    if (lessonClash) return { ok: false, message: lessonClash }
    for (const prompt of lesson.socraticPrompts) {
      const clash = claim(prompt.id)
      if (clash) return { ok: false, message: clash }
    }
    for (const review of lesson.spacedReview) {
      const clash = claim(review.id)
      if (clash) return { ok: false, message: clash }
    }
  }
  for (const question of diagnostic) {
    const clash = claim(question.id)
    if (clash) return { ok: false, message: clash }
  }
  return {
    ok: true,
    week: {
      weekNumber,
      id: expectedId,
      title: title.value,
      subtitle: subtitle.value,
      storyArc: storyArc.value,
      plainEnglish: plainEnglish.value,
      estimatedHours: estimatedHours.value,
      subskills,
      diagnostic,
      lessons,
    },
  }
}
