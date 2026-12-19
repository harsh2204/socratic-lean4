import { PlainEnglish } from './StudyTools'
import { useEffect, useState } from 'react'
import type { Lesson, SocraticPrompt, SpacedReview, WeekFile } from '../content/schema'
import { LeanCode } from '../lib/highlight'
import { applyEffect, type Effect } from '../lib/mastery'
import { choiceOrder, initialSession, isPracticeComplete, reduceSession, resumeReview, type QuestionShape, type Session } from '../lib/practice'
import { evidenceFor, lessonKey, type Progress } from '../lib/progress'
import { hrefFor } from '../lib/route'

type FlowItem =
  | { kind: 'teach'; prompt: SocraticPrompt; edge: boolean; subskillId: string }
  | { kind: 'review'; review: SpacedReview }

type LessonPageProps = {
  week: WeekFile
  lesson: Lesson
  progress: Progress
  onProgress: (progress: Progress) => void
}

function promptTypeLabel(type: SocraticPrompt['type']): string {
  switch (type) {
    case 'predict':
      return 'Predict'
    case 'spot-the-flaw':
      return 'Spot the flaw'
    case 'counterexample':
      return 'Counterexample'
    case 'explain-why':
      return 'Explain why'
    default: {
      const unexpected: never = type
      return unexpected
    }
  }
}

function flowOf(lesson: Lesson): FlowItem[] {
  const teaching: FlowItem[] = lesson.socraticPrompts.map((prompt, index) => ({
    kind: 'teach',
    prompt,
    edge: !lesson.socraticPrompts.slice(index + 1).some((later) => later.subskillId === prompt.subskillId),
    subskillId: prompt.subskillId,
  }))
  const reviews: FlowItem[] = lesson.spacedReview.map((review) => ({ kind: 'review', review }))
  return [...teaching, ...reviews]
}

function shapeOf(item: FlowItem): QuestionShape {
  if (item.kind === 'review') {
    return { role: 'review', hasDevil: false }
  }
  return { role: item.edge ? 'edge' : 'teach', hasDevil: true }
}

function targetOf(item: FlowItem): string {
  return item.kind === 'review' ? item.review.fromSubskillId : item.subskillId
}

export function LessonPage({ week, lesson, progress, onProgress }: LessonPageProps) {
  const flow = flowOf(lesson)
  const key = lessonKey(week.id, lesson.id)
  const saved = progress.lessons[key] ?? initialSession()
  const current = flow[saved.index]
  const session = current?.kind === 'review' ? resumeReview(saved, current.review.id) : saved
  const [selected, setSelected] = useState<number | null>(null)
  useEffect(() => {
    setSelected(null)
    if (session.index > 0) {
      document.getElementById('question-prompt')?.focus({ preventScroll: true })
    }
    window.scrollTo(0, 0)
  }, [session.index, key])

  const save = (nextSession: Session, effect: Effect | null, item: FlowItem | undefined) => {
    const evidence = { ...progress.evidence }
    if (effect && item) {
      const subskillId = targetOf(item)
      evidence[subskillId] = applyEffect(evidenceFor(progress, subskillId), effect)
    }
    onProgress({
      ...progress,
      evidence,
      lessons: {
        ...progress.lessons,
        [key]: item?.kind === 'review' ? { ...nextSession, reviewId: item.review.id } : nextSession,
      },
    })
  }

  if (flow.length === 0) {
    return (
      <article className="page">
        <h1>{lesson.title}</h1>
        <p>This lesson has no questions yet.</p>
      </article>
    )
  }

  if (isPracticeComplete(session, flow.length)) {
    return (
      <article className="page">
        <p className="eyebrow">
          Week {week.weekNumber} · Lesson {lesson.number}
        </p>
        <h1>{lesson.title}</h1>
        <PlainEnglish lesson={lesson} />
        <p className="lede">The questions are done. The proof is still yours to write.</p>
        <p>
          <a className="button" href={hrefFor({ name: 'exercise', weekNumber: week.weekNumber, lessonId: lesson.id })}>
            Open the exercise
          </a>
        </p>
        <p className="actions">
          <button
            type="button"
            onClick={() => save(initialSession(), null, undefined)}
          >
            Practice this lesson again
          </button>
          <a href={hrefFor({ name: 'week', weekNumber: week.weekNumber })}>Back to the week</a>
        </p>
      </article>
    )
  }

  const item = flow[session.index]
  if (!item) {
    return null
  }
  const shape = shapeOf(item)
  const label = item.kind === 'teach' ? promptTypeLabel(item.prompt.type) : 'Spaced review'
  const question = item.kind === 'teach' ? item.prompt : item.review
  const { prompt, codeSnippet, options, explanation, correctIndex } = question
  const hinted = session.hintsOpened > 0
  const correctText = options[correctIndex] ?? ''

  const submit = () => {
    if (selected === null || (session.phase !== 'ask' && session.phase !== 'feedback')) {
      return
    }
    const step = reduceSession(session, { type: 'submit', correct: selected === correctIndex }, shape)
    save(step.session, step.effect, item)
  }

  return (
    <article className="page">
      <p className="eyebrow">
        Week {week.weekNumber} · Lesson {lesson.number} · {session.index + 1} of {flow.length} · {label}
      </p>
      <h1>{lesson.title}</h1>
      {session.index === 0 && session.phase === 'ask' ? <p className="lede">{lesson.summary}</p> : null}
      <PlainEnglish lesson={lesson} />
      <section className="question" aria-labelledby="question-prompt">
        <h2 tabIndex={-1} id="question-prompt" data-testid="question-prompt">
          {prompt}
        </h2>
        {codeSnippet ? <LeanCode source={codeSnippet} /> : null}
        {session.phase === 'ask' || session.phase === 'feedback' ? (
          <>
            <div className="choices">
              {choiceOrder(question.id, options).map((optionIndex) => (
                <button
                  key={optionIndex}
                  type="button"
                  className={selected === optionIndex ? 'choice is-selected' : 'choice'}
                  aria-pressed={selected === optionIndex}
                  data-testid={`choice-${optionIndex}`}
                  onClick={() => setSelected(optionIndex)}
                >
                  {options[optionIndex]}
                </button>
              ))}
            </div>
            <div className="actions">
              <button type="button" className="button" data-testid="submit-answer" disabled={selected === null} onClick={submit}>
                Check
              </button>
              {item.kind === 'teach' && !hinted && session.phase === 'ask' && (
                <button type="button" data-testid="hint-button"
                  onClick={() => save(reduceSession(session, { type: 'hint' }, shape).session, null, item)}>
                  Hint
                </button>
              )}
              {session.attempts > 0 ? (
                <button
                  type="button"
                  data-testid="reveal-button"
                  onClick={() => {
                    const step = reduceSession(session, { type: 'reveal' }, shape)
                    save(step.session, step.effect, item)
                  }}
                >
                  Show the answer
                </button>
              ) : null}
            </div>
          </>
        ) : null}
        {session.phase === 'ask' && hinted && item.kind === 'teach' && (
          <p className="feedback" role="status">{item.prompt.wrongHint}</p>
        )}
        {session.phase === 'feedback' ? (
          <div className="feedback is-wrong" data-testid="feedback" role="status">
            <p>That choice does not hold.</p>
            {item.kind === 'teach' ? <p>{item.prompt.wrongHint}</p> : <p>Try a small example or look up the unfamiliar term in the decoder. Which choices can you rule out?</p>}
          </div>
        ) : null}
        {session.phase === 'devil' && item.kind === 'teach' ? (
          <div className="feedback devil" data-testid="feedback" role="status">
            <p><strong>Your answer</strong> · {correctText}</p>
            <p>Defend your answer out loud before continuing.</p>
            <p>{item.prompt.devilsAdvocate}</p>
            <div className="choices">
              <button
                type="button"
                className="choice"
                data-testid="choice-0"
                onClick={() => {
                  const step = reduceSession(session, { type: 'submitDevil', correct: true }, shape)
                  save(step.session, step.effect, item)
                }}
              >
                I can explain why.
              </button>
              <button
                type="button"
                className="choice"
                data-testid="choice-1"
                onClick={() => {
                  const step = reduceSession(session, { type: 'submitDevil', correct: false }, shape)
                  save(step.session, step.effect, item)
                }}
              >
                I need the explanation.
              </button>
            </div>
          </div>
        ) : null}
        {session.phase === 'resolved' ? (
          <div className={session.revealed || session.devilCorrect === false ? 'feedback is-wrong' : 'feedback is-right'} data-testid="feedback" role="status">
            <p>{session.revealed || session.devilCorrect === false ? 'Let’s walk through it.' : 'Recorded.'}</p>
            <p>{explanation}</p>
            <p><strong>Correct choice</strong> · {correctText}</p>
            <button
              type="button"
              className="button"
              data-testid="continue"
              onClick={() => save(reduceSession(session, { type: 'continue', questionCount: flow.length }, shape).session, null, item)}
            >
              {session.index + 1 >= flow.length ? 'Finish lesson' : 'Next question'}
            </button>
          </div>
        ) : null}
      </section>
      <p className="actions">
        <a href={hrefFor({ name: 'week', weekNumber: week.weekNumber })}>Back to the week</a>
        <a href={hrefFor({ name: 'exercise', weekNumber: week.weekNumber, lessonId: lesson.id })}>Open the exercise</a>
      </p>
    </article>
  )
}
