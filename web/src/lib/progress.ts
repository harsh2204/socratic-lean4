import { emptyEvidence, type Evidence } from './mastery.ts'
import type { Session } from './practice.ts'

export const PROGRESS_VERSION = 1
export const STORAGE_KEY = 'socratic-lean4.progress.v1'

export type DiagnosticAnswer = {
  questionId: string
  choiceIndex: number
  correct: boolean
}

export type DiagnosticRecord = {
  completed: boolean
  answers: DiagnosticAnswer[]
}

export type Progress = {
  version: typeof PROGRESS_VERSION
  evidence: Record<string, Evidence>
  completedExercises: string[]
  diagnostics: Record<string, DiagnosticRecord>
  lessons: Record<string, Session>
}

export function lessonKey(weekId: string, lessonId: string): string {
  return `${weekId}:${lessonId}`
}

export function emptyProgress(): Progress {
  return {
    version: PROGRESS_VERSION,
    evidence: {},
    completedExercises: [],
    diagnostics: {},
    lessons: {},
  }
}

function isEvidence(value: unknown): value is Evidence {
  if (typeof value !== 'object' || value === null) {
    return false
  }
  const record = value as Record<string, unknown>
  const diagnostic = record.diagnostic
  return (
    typeof record.cleanSolves === 'number' &&
    typeof record.hintedSolves === 'number' &&
    typeof record.reveals === 'number' &&
    typeof record.defended === 'number' &&
    typeof record.edgeSolved === 'boolean' &&
    typeof record.reviewPasses === 'number' &&
    typeof record.reviewFails === 'number' &&
    (diagnostic === 'unasked' || diagnostic === 'right' || diagnostic === 'wrong')
  )
}

function isSession(value: unknown): value is Session {
  if (typeof value !== 'object' || value === null) {
    return false
  }
  const record = value as Record<string, unknown>
  const phase = record.phase
  return (
    typeof record.index === 'number' &&
    (phase === 'ask' || phase === 'feedback' || phase === 'devil' || phase === 'resolved') &&
    typeof record.attempts === 'number' &&
    typeof record.hintsOpened === 'number' &&
    typeof record.devilAttempts === 'number' &&
    typeof record.mainClean === 'boolean' &&
    typeof record.revealed === 'boolean' &&
    (record.devilCorrect === null || typeof record.devilCorrect === 'boolean')
  )
}

function isDiagnosticRecord(value: unknown): value is DiagnosticRecord {
  if (typeof value !== 'object' || value === null) {
    return false
  }
  const record = value as Record<string, unknown>
  if (typeof record.completed !== 'boolean' || !Array.isArray(record.answers)) {
    return false
  }
  return record.answers.every((answer) => {
    if (typeof answer !== 'object' || answer === null) {
      return false
    }
    const item = answer as Record<string, unknown>
    return typeof item.questionId === 'string' && typeof item.choiceIndex === 'number' && typeof item.correct === 'boolean'
  })
}

export function parseProgress(value: unknown): Progress | null {
  if (typeof value !== 'object' || value === null) {
    return null
  }
  const record = value as Record<string, unknown>
  if (record.version !== PROGRESS_VERSION) {
    return null
  }
  if (typeof record.evidence !== 'object' || record.evidence === null || Array.isArray(record.evidence)) {
    return null
  }
  if (!Array.isArray(record.completedExercises) || !record.completedExercises.every((item) => typeof item === 'string')) {
    return null
  }
  if (typeof record.diagnostics !== 'object' || record.diagnostics === null || Array.isArray(record.diagnostics)) {
    return null
  }
  if (typeof record.lessons !== 'object' || record.lessons === null || Array.isArray(record.lessons)) {
    return null
  }
  const progress = emptyProgress()
  for (const [subskillId, stored] of Object.entries(record.evidence as Record<string, unknown>)) {
    if (!isEvidence(stored)) {
      return null
    }
    progress.evidence[subskillId] = stored
  }
  for (const [weekId, stored] of Object.entries(record.diagnostics as Record<string, unknown>)) {
    if (!isDiagnosticRecord(stored)) {
      return null
    }
    progress.diagnostics[weekId] = stored
  }
  for (const [key, stored] of Object.entries(record.lessons as Record<string, unknown>)) {
    if (!isSession(stored)) {
      return null
    }
    progress.lessons[key] = stored
  }
  progress.completedExercises = record.completedExercises
  return progress
}

export function loadProgress(storage: Storage): Progress {
  const raw = storage.getItem(STORAGE_KEY)
  if (!raw) {
    return emptyProgress()
  }
  try {
    const parsed: unknown = JSON.parse(raw)
    return parseProgress(parsed) ?? emptyProgress()
  } catch {
    return emptyProgress()
  }
}

export function saveProgress(storage: Storage, progress: Progress): void {
  storage.setItem(STORAGE_KEY, JSON.stringify(progress))
}

export function evidenceFor(progress: Progress, subskillId: string): Evidence {
  return progress.evidence[subskillId] ?? emptyEvidence()
}
