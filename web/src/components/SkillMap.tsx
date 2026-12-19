import { emptyEvidence, levelLabel, masteryLevel, type Evidence } from '../lib/mastery'
import type { Subskill } from '../content/schema'

type SkillMapProps = {
  subskills: readonly Subskill[]
  evidence: Readonly<Record<string, Evidence>>
}

const TICKS = [0, 1, 2, 3, 4] as const

export function SkillMap({ subskills, evidence }: SkillMapProps) {
  if (subskills.length === 0) {
    return null
  }
  return (
    <ol className="skill-map" data-testid="skill-map">
      {subskills.map((subskill) => {
        const level = masteryLevel(evidence[subskill.id] ?? emptyEvidence())
        return (
          <li key={subskill.id}>
            <div className="skill-head">
              <h3>{subskill.name}</h3>
              <p>
                {level} · {levelLabel(level)}
              </p>
            </div>
            <p className="skill-copy">{subskill.description}</p>
            <div className="ticks" aria-label={`${subskill.name}, mastery ${level} of 5`}>
              {TICKS.map((tick) => (
                <span key={tick} className={tick < level ? 'tick on' : 'tick'} />
              ))}
            </div>
          </li>
        )
      })}
    </ol>
  )
}
