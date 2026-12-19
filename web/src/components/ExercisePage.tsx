import { useState } from 'react'
import type { Lesson, WeekFile } from '../content/schema'
import { LeanCode } from '../lib/highlight'
import { copyText, githubFileUrl, leanWebUrl } from '../lib/leanWeb'
import type { Progress } from '../lib/progress'
import { hrefFor } from '../lib/route'

type ExercisePageProps = {
  week: WeekFile
  lesson: Lesson
  source: string | undefined
  progress: Progress
  onProgress: (progress: Progress) => void
}

export function ExercisePage({ week, lesson, source, progress, onProgress }: ExercisePageProps) {
  const [copied, setCopied] = useState(false)
  const [copyFailed, setCopyFailed] = useState(false)
  const completed = progress.completedExercises.includes(lesson.exercisePath)
  const toggleComplete = () => {
    const completedExercises = completed
      ? progress.completedExercises.filter((path) => path !== lesson.exercisePath)
      : [...progress.completedExercises, lesson.exercisePath]
    onProgress({ ...progress, completedExercises })
  }

  return (
    <article className="page">
      <p className="eyebrow">
        Week {week.weekNumber} · Lesson {lesson.number} · Exercise
      </p>
      <h1>{lesson.title}</h1>
      <p className="lede">{lesson.summary}</p>
      <p>
        The stubs are marked <code>sorry</code>. Their types are the specs. Replace each <code>sorry</code> with a term or a
        proof. Stay in this file — the solution key is not loaded into the site.
      </p>
      {source ? (
        <>
          <div className="actions">
            <a className="button" data-testid="lean-web-link" href={leanWebUrl(source)} target="_blank" rel="noreferrer">
              Open in Lean 4 Web
            </a>
            <button
              type="button"
              data-testid="copy-lean"
              onClick={() => {
                void copyText(source).then((ok) => {
                  setCopied(ok)
                  setCopyFailed(!ok)
                })
              }}
            >
              {copied ? 'Copied' : 'Copy .lean'}
            </button>
            <a href={githubFileUrl(lesson.exercisePath)} target="_blank" rel="noreferrer">
              View on GitHub
            </a>
          </div>
          {copyFailed ? (
            <p role="status">The browser refused the clipboard. Select the source below and copy it yourself.</p>
          ) : null}
          <LeanCode source={source} />
        </>
      ) : (
        <p role="alert">
          <code>{lesson.exercisePath}</code> is not in the site bundle. The week file names it, and the site loads every file under{' '}
          <code>Exercises/</code>.
        </p>
      )}
      <h2>Hints</h2>
      <ol className="hint-list">
        {lesson.hints.map((hint) => (
          <li key={hint.level}>
            <strong>Hint {hint.level}.</strong> {hint.text}
          </li>
        ))}
      </ol>
      <p className="note">Per-stub ladders live in the <code>Hints.md</code> next to the exercise, for when you are in an editor.</p>
      <p className="actions">
        <button type="button" className="button" onClick={toggleComplete} aria-pressed={completed}>
          {completed ? 'Marked complete' : 'Mark exercise complete'}
        </button>
        <a href={hrefFor({ name: 'lesson', weekNumber: week.weekNumber, lessonId: lesson.id })}>Back to the questions</a>
      </p>
    </article>
  )
}
