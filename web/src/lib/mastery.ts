export type MasteryLevel = 0 | 1 | 2 | 3 | 4 | 5

export const LEVEL_LABELS = [
  'Unaware',
  'Heard of it',
  'Can follow along',
  'Can do with help',
  'Can do independently',
  'Can teach it',
] as const

export type DiagnosticMark = 'unasked' | 'right' | 'wrong'

export type Evidence = {
  cleanSolves: number
  hintedSolves: number
  reveals: number
  defended: number
  edgeSolved: boolean
  reviewPasses: number
  reviewFails: number
  diagnostic: DiagnosticMark
}

export type Effect = {
  kind: 'clean' | 'hinted' | 'reveal'
  defended: boolean
  edge: boolean
  review: 'na' | 'pass' | 'fail'
}

export function emptyEvidence(): Evidence {
  return {
    cleanSolves: 0,
    hintedSolves: 0,
    reveals: 0,
    defended: 0,
    edgeSolved: false,
    reviewPasses: 0,
    reviewFails: 0,
    diagnostic: 'unasked',
  }
}

function clampLevel(value: number): MasteryLevel {
  if (value <= 0) return 0
  if (value >= 5) return 5
  if (value === 1) return 1
  if (value === 2) return 2
  if (value === 3) return 3
  return 4
}

export function masteryLevel(evidence: Evidence): MasteryLevel {
  let base = 0
  if (evidence.diagnostic === 'right') {
    base = 2
  } else if (evidence.diagnostic === 'wrong' || evidence.hintedSolves + evidence.reveals + evidence.cleanSolves > 0) {
    base = 1
  }
  if (evidence.cleanSolves >= 1) {
    base = Math.max(base, 2)
  }
  if (evidence.cleanSolves >= 2) {
    base = Math.max(base, 3)
  }
  if (evidence.cleanSolves >= 2 && evidence.defended >= 1) {
    base = Math.max(base, 4)
  }
  if (evidence.cleanSolves >= 3 && evidence.defended >= 1 && evidence.edgeSolved && evidence.reviewPasses >= 1) {
    base = 5
  }
  const penalty = Math.min(2, evidence.reviewFails)
  return clampLevel(base - penalty)
}

export function levelLabel(level: MasteryLevel): string {
  switch (level) {
    case 0:
      return LEVEL_LABELS[0]
    case 1:
      return LEVEL_LABELS[1]
    case 2:
      return LEVEL_LABELS[2]
    case 3:
      return LEVEL_LABELS[3]
    case 4:
      return LEVEL_LABELS[4]
    case 5:
      return LEVEL_LABELS[5]
    default: {
      const unexpected: never = level
      return unexpected
    }
  }
}

export function applyEffect(evidence: Evidence, effect: Effect): Evidence {
  const next: Evidence = { ...evidence }
  switch (effect.kind) {
    case 'clean':
      next.cleanSolves += 1
      break
    case 'hinted':
      next.hintedSolves += 1
      break
    case 'reveal':
      next.reveals += 1
      break
    default: {
      const unexpected: never = effect.kind
      return unexpected
    }
  }
  if (effect.defended) {
    next.defended += 1
  }
  if (effect.edge) {
    next.edgeSolved = true
  }
  switch (effect.review) {
    case 'na':
      break
    case 'pass':
      next.reviewPasses += 1
      next.reviewFails = Math.max(0, next.reviewFails - 1)
      break
    case 'fail':
      next.reviewFails += 1
      break
    default: {
      const unexpected: never = effect.review
      return unexpected
    }
  }
  return next
}

export function applyDiagnostic(evidence: Evidence, correct: boolean): Evidence {
  return { ...evidence, diagnostic: correct ? 'right' : 'wrong' }
}

export function masteryPercent(subskillIds: readonly string[], evidenceById: Readonly<Record<string, Evidence>>): number {
  if (subskillIds.length === 0) {
    return 0
  }
  const total = subskillIds.reduce((sum, subskillId) => {
    const evidence = evidenceById[subskillId] ?? emptyEvidence()
    return sum + masteryLevel(evidence)
  }, 0)
  return Math.round((total / (subskillIds.length * 5)) * 100)
}

export function weakestSubskill(
  subskillIds: readonly string[],
  evidenceById: Readonly<Record<string, Evidence>>,
): string | null {
  let bestId: string | null = null
  let bestLevel = 6
  for (const subskillId of subskillIds) {
    const level = masteryLevel(evidenceById[subskillId] ?? emptyEvidence())
    if (level < bestLevel) {
      bestLevel = level
      bestId = subskillId
    }
  }
  return bestId
}
