import type { ReactNode } from 'react'
import { COURSE_LENGTH, formatEstimatedHours, roadmapWeek, type RoadmapWeek, type WeekFile } from '../content/schema'
import type { DiscoveredCourse } from '../../courseData'
import { hrefFor } from '../lib/route'
import { masteryPercent } from '../lib/mastery'
import type { Progress } from '../lib/progress'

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
      <p className="eyebrow">Week {week.weekNumber} · about {formatEstimatedHours(week.estimatedHours)}</p>
      <h2>{week.title}</h2>
      <p>{week.plainEnglish}</p>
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
            Build a small stack machine and prove its compiler gives the same answers as the source program.
            You’ll predict results, challenge claims and write proofs that Lean checks.
          </p>
          <div className="actions">
            {course.weeks[0] && (
              <a className="button" href={hrefFor({ name: 'week', weekNumber: course.weeks[0].weekNumber })}>
                Start Week {course.weeks[0].weekNumber}
              </a>
            )}
          </div>
        </div>
        <aside className="machine">
          <h2>New to formal proofs?</h2>
          <p>If you can trace a function, you can start here. Try a prediction before reading the choices.</p>
          <p>When notation gets in the way, open the decoder above or the Plain-English Explainer beside a question.</p>
          <p>Already comfortable with proofs? Start with the placement or jump straight into a lesson.</p>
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
    </>
  )
}
