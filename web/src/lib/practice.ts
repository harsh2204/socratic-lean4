export type Phase = 'ask' | 'feedback' | 'devil' | 'resolved'

export type Session = {
  reviewId?: string
  index: number
  phase: Phase
  attempts: number
  hintsOpened: number
  devilAttempts: number
  mainClean: boolean
  revealed: boolean
  devilCorrect: boolean | null
}

export type QuestionShape = {
  role: 'diagnostic' | 'teach' | 'review' | 'edge'
  hasDevil: boolean
}

export type Effect = {
  kind: 'clean' | 'hinted' | 'reveal'
  defended: boolean
  edge: boolean
  review: 'na' | 'pass' | 'fail'
}

export type Action =
  | { type: 'submit'; correct: boolean }
  | { type: 'submitDevil'; correct: boolean }
  | { type: 'hint' }
  | { type: 'reveal' }
  | { type: 'continue'; questionCount: number }

export type Step = {
  session: Session
  effect: Effect | null
}

export function initialSession(): Session {
  return {
    index: 0,
    phase: 'ask',
    attempts: 0,
    hintsOpened: 0,
    devilAttempts: 0,
    mainClean: false,
    revealed: false,
    devilCorrect: null,
  }
}

/** Older completed sessions kept the last answer's resolved phase at the next index.
 * When reviews are appended, ask the new question instead of immediately revealing it. */
export function resumeReview(saved: Session, reviewId: string): Session {
  const changed = saved.reviewId ? saved.reviewId !== reviewId : reviewId.includes('-recall-')
  if (saved.phase === 'devil' || (saved.phase === 'resolved' && changed)) {
    return { ...initialSession(), index: saved.index }
  }
  return saved
}

function reviewMark(
  session: Session,
  question: QuestionShape,
  kind: Effect['kind'],
  devilCorrect: boolean | null,
): Effect['review'] {
  if (question.role !== 'review') {
    return 'na'
  }
  const devilOk = devilCorrect === null || devilCorrect
  const passed =
    kind !== 'reveal' && session.attempts === 1 && session.hintsOpened <= 1 && !session.revealed && devilOk
  return passed ? 'pass' : 'fail'
}

function makeEffect(
  session: Session,
  question: QuestionShape,
  kind: Effect['kind'],
  defended: boolean,
  devilCorrect: boolean | null,
): Effect {
  return {
    kind,
    defended,
    edge: question.role === 'edge' && kind === 'clean',
    review: reviewMark(session, question, kind, devilCorrect),
  }
}

export function reduceSession(session: Session, action: Action, question: QuestionShape): Step {
  switch (action.type) {
    case 'hint': {
      if ((session.phase !== 'ask' && session.phase !== 'feedback') || session.hintsOpened >= 3) {
        return { session, effect: null }
      }
      return { session: { ...session, hintsOpened: session.hintsOpened + 1 }, effect: null }
    }
    case 'reveal': {
      if (session.phase === 'resolved' || session.phase === 'devil') {
        return { session, effect: null }
      }
      const next: Session = { ...session, phase: 'resolved', revealed: true }
      return {
        session: next,
        effect: makeEffect(next, question, 'reveal', false, null),
      }
    }
    case 'submit': {
      if (session.phase !== 'ask' && session.phase !== 'feedback') {
        return { session, effect: null }
      }
      const attempts = session.attempts + 1
      if (!action.correct) {
        return { session: { ...session, attempts, phase: 'feedback' }, effect: null }
      }
      const mainClean = attempts === 1 && session.hintsOpened === 0 && !session.revealed
      const answered: Session = { ...session, attempts, mainClean }
      if (question.hasDevil) {
        return { session: { ...answered, phase: 'devil', devilCorrect: null }, effect: null }
      }
      const kind = mainClean ? 'clean' : 'hinted'
      const resolved: Session = { ...answered, phase: 'resolved' }
      return { session: resolved, effect: makeEffect(resolved, question, kind, false, null) }
    }
    case 'submitDevil': {
      if (session.phase !== 'devil') {
        return { session, effect: null }
      }
      const devilAttempts = session.devilAttempts + 1
      const defended = action.correct && devilAttempts === 1
      const kind = session.mainClean && defended ? 'clean' : 'hinted'
      const resolved: Session = {
        ...session,
        devilAttempts,
        devilCorrect: action.correct,
        phase: 'resolved',
      }
      return {
        session: resolved,
        effect: makeEffect(resolved, question, kind, defended, action.correct),
      }
    }
    case 'continue': {
      if (session.phase !== 'resolved') {
        return { session, effect: null }
      }
      const nextIndex = session.index + 1
      if (nextIndex >= action.questionCount) {
        return { session: { ...session, index: nextIndex }, effect: null }
      }
      return { session: { ...initialSession(), index: nextIndex }, effect: null }
    }
    default: {
      const unexpected: never = action
      return unexpected
    }
  }
}

export function isPracticeComplete(session: Session, questionCount: number): boolean {
  return session.index >= questionCount
}

/** Rotate display positions deterministically. Stored answers still use the original indices. */
export function choiceOrder(id: string, options: string[]): number[] {
  let offset = 0
  for (const char of id) offset = (offset * 31 + char.charCodeAt(0)) >>> 0
  return options.map((_, index) => (offset + index) % options.length)
}
