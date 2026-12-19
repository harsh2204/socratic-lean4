import type { ReactNode } from 'react'
import { COURSE_LENGTH, formatEstimatedHours, roadmapWeek, type RoadmapWeek, type WeekFile } from '../content/schema'
import type { DiscoveredCourse } from '../../courseData'
import { hrefFor } from '../lib/route'
import { masteryPercent } from '../lib/mastery'
import type { Progress } from '../lib/progress'
import { SkillMap } from './SkillMap'

type HomePageProps = {
  course: DiscoveredCourse
  progress: Progress
}

function openCard(week: WeekFile, progress: Progress) {
  const percent = masteryPercent(
    week.subskills.map((subskill) => subskill.id),
    progress.evidence,
  )
  return (
    <a className="week-card is-open" href={hrefFor({ name: 'week', weekNumber: week.weekNumber })} data-testid={`week-card-${week.id}`}>
      <p className="eyebrow">Week {week.weekNumber} · Open · about {formatEstimatedHours(week.estimatedHours)}</p>
      <h2>{week.title}</h2>
      <p className="subtitle">{week.subtitle}</p>
      <p>{week.storyArc}</p>
      <p className="meta">
        {week.lessons.length} lessons · mastery {percent}%
      </p>
    </a>
  )
}

function upcomingCard(week: RoadmapWeek) {
  return (
    <article className="week-card is-upcoming" data-testid={`week-placeholder-${week.id}`}>
      <p className="eyebrow">Week {week.weekNumber} · Upcoming · about {formatEstimatedHours(week.estimatedHours)}</p>
      <h2>{week.title}</h2>
      <p className="subtitle">{week.subtitle}</p>
      <p>{week.storyArc}</p>
      <p className="note">
        The interactive lesson opens on its own when <code>content/{week.id}.json</code> lands. This site does not need an edit.
      </p>
    </article>
  )
}

export function HomePage({ course, progress }: HomePageProps) {
  const cards: ReactNode[] = []
  for (let weekNumber = 1; weekNumber <= COURSE_LENGTH; weekNumber += 1) {
    const week = course.weeks.find((item) => item.weekNumber === weekNumber)
    const error = course.errors.find((item) => item.weekNumber === weekNumber)
    const roadmap = roadmapWeek(weekNumber)
    if (week) {
      cards.push(<li key={week.id}>{openCard(week, progress)}</li>)
    } else if (error && roadmap) {
      cards.push(
        <li key={roadmap.id}>
          <article className="week-card is-error" data-testid={`week-error-${roadmap.id}`}>
            <p className="eyebrow">Week {weekNumber} · Needs a fix</p>
            <h2>{roadmap.title}</h2>
            <p>{error.message}</p>
          </article>
        </li>,
      )
    } else if (roadmap) {
      cards.push(<li key={roadmap.id}>{upcomingCard(roadmap)}</li>)
    }
  }
  const looseErrors = course.errors.filter((error) => error.weekNumber === null)

  return (
    <>
      <section className="hero">
        <div className="hero-copy">
          <p className="eyebrow">A six-week engineering course</p>
          <h1>Building &amp; Verifying MiniVM</h1>
          <p className="lede">
            You start where a strong engineer starts with Lean 4: types, functions, and proofs that are programs. Six weeks later
            you ship MiniVM, a formally verified stack machine, and a compiler pass that emits its bytecode and proves the pass
            preserves meaning.
          </p>
          <p>
            Week 1 does not build the machine. It builds the reflexes the machine&apos;s proofs will spend: predict a type, read a
            compiler error as a failed spec, rewrite an equation, and kill a false universal with one counterexample. Each later
            week puts those reflexes to work on a larger piece of the same machine.
          </p>
        </div>
        <aside className="machine" aria-label="MiniVM, the machine this course builds">
          <p className="eyebrow">The machine</p>
          <ol>
            <li>
              <span>operand stack</span>
              <small>Week 3</small>
            </li>
            <li>
              <span>call frame</span>
              <small>Week 4</small>
            </li>
            <li>
              <span>bytecode</span>
              <small>Weeks 4–5</small>
            </li>
            <li>
              <span>compiler pass</span>
              <small>Week 6</small>
            </li>
          </ol>
          <p>One story. The weeks that are not interactive yet stay on the map as placeholders.</p>
        </aside>
      </section>
      {looseErrors.length > 0 ? (
        <div className="banner" role="alert">
          {looseErrors.map((error) => (
            <p key={error.source}>{error.message}</p>
          ))}
        </div>
      ) : null}
      <ol className="week-list">{cards}</ol>
      {course.weeks.map((week) => (
        <section key={week.id} className="home-map">
          <h2>
            Week {week.weekNumber} · {week.title}
          </h2>
          <SkillMap subskills={week.subskills} evidence={progress.evidence} />
        </section>
      ))}
    </>
  )
}
