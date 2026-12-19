import { useState } from 'react'
import type { WeekFile } from '../content/schema'
import { masteryPercent } from '../lib/mastery'
import { emptyProgress, parseProgress, type Progress } from '../lib/progress'
import { hrefFor } from '../lib/route'
import { SkillMap } from './SkillMap'

type ProgressPageProps = {
  weeks: readonly WeekFile[]
  progress: Progress
  onProgress: (progress: Progress) => void
}

export function ProgressPage({ weeks, progress, onProgress }: ProgressPageProps) {
  const [importError, setImportError] = useState<string | null>(null)
  const [confirmReset, setConfirmReset] = useState(false)
  const openIds = weeks.flatMap((week) => week.subskills.map((subskill) => subskill.id))
  const percent = masteryPercent(openIds, progress.evidence)

  const exportProgress = () => {
    const blob = new Blob([JSON.stringify(progress, null, 2)], { type: 'application/json' })
    const url = URL.createObjectURL(blob)
    const anchor = document.createElement('a')
    anchor.href = url
    anchor.download = 'socratic-lean4-progress.json'
    anchor.click()
    URL.revokeObjectURL(url)
  }

  return (
    <article className="page">
      <p className="eyebrow">On this browser</p>
      <h1>Progress</h1>
      <p className="lede">
        Mastery for the weeks that are open is {percent}%. Upcoming weeks are not scored. The record stays in local storage until
        you export it or erase it.
      </p>
      {weeks.map((week) => (
        <section key={week.id}>
          <h2>
            <a href={hrefFor({ name: 'week', weekNumber: week.weekNumber })}>
              Week {week.weekNumber} · {week.title}
            </a>
          </h2>
          <SkillMap subskills={week.subskills} evidence={progress.evidence} />
        </section>
      ))}
      {weeks.length === 0 ? <p>No week file is loaded, so there is nothing to score yet.</p> : null}
      <div className="actions">
        <button type="button" className="button" data-testid="export-progress" onClick={exportProgress}>
          Export JSON
        </button>
        <label className="file-button">
          Import JSON
          <input
            data-testid="import-progress"
            type="file"
            accept="application/json,.json"
            onChange={(event) => {
              const file = event.target.files?.[0]
              event.target.value = ''
              if (!file) {
                return
              }
              void file.text().then((text) => {
                try {
                  const parsed: unknown = JSON.parse(text)
                  const progressFile = parseProgress(parsed)
                  if (!progressFile) {
                    setImportError('That file is not a progress record from this course.')
                    return
                  }
                  setImportError(null)
                  setConfirmReset(false)
                  onProgress(progressFile)
                } catch {
                  setImportError('That file is not JSON.')
                }
              })
            }}
          />
        </label>
        {confirmReset ? (
          <button
            type="button"
            className="danger"
            data-testid="reset-progress"
            onClick={() => {
              onProgress(emptyProgress())
              setConfirmReset(false)
            }}
          >
            Erase the mastery record
          </button>
        ) : (
          <button type="button" data-testid="reset-progress" onClick={() => setConfirmReset(true)}>
            Reset progress
          </button>
        )}
      </div>
      {importError ? (
        <p role="alert" className="feedback is-wrong">
          {importError}
        </p>
      ) : null}
      <p className="note">Export keeps a copy you can move. Import replaces the record on this browser. Reset erases it after a second click.</p>
    </article>
  )
}
