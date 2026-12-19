import { choiceOrder } from '../lib/practice'
import { useState } from 'react'
import type { DiagnosticQuestion, WeekFile } from '../content/schema'
import { LeanCode } from '../lib/highlight'
import { applyDiagnostic } from '../lib/mastery'
import { evidenceFor, type Progress } from '../lib/progress'
import { hrefFor } from '../lib/route'

type DiagnosticPageProps = {
  week: WeekFile
  progress: Progress
  onProgress: (progress: Progress) => void
}

function difficultyLabel(question: DiagnosticQuestion): string {
  switch (question.difficulty) {
    case 'easy':
      return 'Easy'
    case 'medium':
      return 'Medium'
    case 'hard':
      return 'Hard'
    default: {
      const unexpected: never = question.difficulty
      return unexpected
    }
  }
}

export function DiagnosticPage({ week, progress, onProgress }: DiagnosticPageProps) {
  const record = progress.diagnostics[week.id]
  const [selected, setSelected] = useState<number | null>(null)
  if (record?.completed) {
    const correctCount = record.answers.filter((answer) => answer.correct).length
    return (
      <article className="page">
        <p className="eyebrow">Week {week.weekNumber} placement</p>
        <h1>
          {correctCount} of {week.diagnostic.length}
        </h1>
        <p className="lede">Use the missed questions to choose your next lesson.</p>
        <ol className="result-list">
          {week.diagnostic.map((question) => {
            const answer = record.answers.find((item) => item.questionId === question.id)
            const chosen = answer ? question.options[answer.choiceIndex] : undefined
            return (
              <li key={question.id} className={answer?.correct ? 'is-right' : 'is-wrong'}>
                <p>{question.prompt}</p>
                <p>{answer?.correct ? 'Your answer holds.' : `Your answer was: ${chosen ?? 'blank'}`}</p>
                {question.codeSnippet && <LeanCode source={question.codeSnippet} />}
                <p><strong>Correct choice</strong> · {question.options[question.correctIndex]}</p>
                <p>{question.explanation}</p>
              </li>
            )
          })}
        </ol>
        <p className="actions">
          <button
            type="button"
            className="button"
            onClick={() => {
              const evidence = { ...progress.evidence }
              for (const question of week.diagnostic) {
                const current = evidenceFor(progress, question.subskillId)
                evidence[question.subskillId] = { ...current, diagnostic: 'unasked' }
              }
              onProgress({
                ...progress,
                evidence,
                diagnostics: {
                  ...progress.diagnostics,
                  [week.id]: { completed: false, answers: [] },
                },
              })
              setSelected(null)
            }}
          >
            Retake the placement
          </button>
          <a href={hrefFor({ name: 'week', weekNumber: week.weekNumber })}>Back to the week</a>
        </p>
      </article>
    )
  }

  const index = record?.answers.length ?? 0
  const question = week.diagnostic[index]
  if (!question) {
    return (
      <article className="page">
        <h1>Placement</h1>
        <p>This week has no placement questions.</p>
      </article>
    )
  }
  const answerPlacement = () => {
    if (selected === null) {
      return
    }
    const correct = selected === question.correctIndex
    const answers = [...(record?.answers ?? []), { questionId: question.id, choiceIndex: selected, correct }]
    const completed = answers.length >= week.diagnostic.length
    const evidence = { ...progress.evidence }
    if (completed) {
      for (const { subskillId } of week.diagnostic) {
        const seen = week.diagnostic.some((item, i) => item.subskillId === subskillId && answers[i]?.correct)
        evidence[subskillId] = applyDiagnostic(evidenceFor(progress, subskillId), seen)
      }
    }
    onProgress({
      ...progress,
      evidence,
      diagnostics: {
        ...progress.diagnostics,
        [week.id]: { completed, answers },
      },
    })
    setSelected(null)
    window.scrollTo(0, 0)
  }

  return (
    <article className="page">
      <p className="eyebrow">
        Placement · {index + 1} of {week.diagnostic.length} · {difficultyLabel(question)}
      </p>
      <h1>{week.title}</h1>
      <p className="lede">Answer from what you already know. The result is not shown until the last question.</p>
      <section className="question" aria-labelledby="question-prompt">
        <h2 id="question-prompt" data-testid="question-prompt">
          {question.prompt}
        </h2>
        {question.codeSnippet ? <LeanCode source={question.codeSnippet} /> : null}
        <div className="choices">
          {choiceOrder(question.id, question.options).map((optionIndex) => (
            <button
              key={optionIndex}
              type="button"
              className={selected === optionIndex ? 'choice is-selected' : 'choice'}
              aria-pressed={selected === optionIndex}
              data-testid={`choice-${optionIndex}`}
              onClick={() => setSelected(optionIndex)}
            >
              {question.options[optionIndex]}
            </button>
          ))}
        </div>
        <div className="actions">
          <button type="button" className="button" data-testid="submit-answer" disabled={selected === null} onClick={answerPlacement}>
            {index + 1 === week.diagnostic.length ? 'Finish placement' : 'Next question'}
          </button>
        </div>
      </section>
    </article>
  )
}
