import { hrefFor } from '../lib/route'
import { isPracticeComplete } from '../lib/practice'
import { lessonKey, type Progress } from '../lib/progress'
import { formatEstimatedHours, type RoadmapWeek, type WeekFile } from '../content/schema'
import { SkillMap } from './SkillMap'

type ReadyProps = {
  status: 'ready'
  week: WeekFile
  progress: Progress
}

type UpcomingProps = {
  status: 'upcoming'
  roadmap: RoadmapWeek
}

type ErrorProps = {
  status: 'error'
  roadmap: RoadmapWeek
  message: string
}

type WeekPageProps = ReadyProps | UpcomingProps | ErrorProps

function lessonPhase(progress: Progress, week: WeekFile, lessonId: string, questionCount: number): string {
  const session = progress.lessons[lessonKey(week.id, lessonId)]
  if (!session) {
    return 'Not started'
  }
  if (isPracticeComplete(session, questionCount)) {
    return 'Practiced'
  }
  return `Question ${session.index + 1} of ${questionCount}`
}

export function WeekPage(props: WeekPageProps) {
  if (props.status === 'upcoming') {
    const { roadmap } = props
    return (
      <article className="page" data-testid={`week-placeholder-${roadmap.id}`}>
        <p className="eyebrow">Week {roadmap.weekNumber}</p>
        <h1>{roadmap.title}</h1>
        <p className="lede">{roadmap.subtitle}</p>
        <p>{roadmap.storyArc}</p>
        <p className="note">
          This week becomes interactive when <code>content/{roadmap.id}.json</code> is added. The page you are on already looks for
          it.
        </p>
        <p>
          <a href={hrefFor({ name: 'home' })}>Back to the course</a>
        </p>
      </article>
    )
  }
  if (props.status === 'error') {
    return (
      <article className="page" data-testid={`week-error-${props.roadmap.id}`}>
        <p className="eyebrow">Week {props.roadmap.weekNumber}</p>
        <h1>{props.roadmap.title}</h1>
        <p role="alert">{props.message}</p>
        <p>
          <a href={hrefFor({ name: 'home' })}>Back to the course</a>
        </p>
      </article>
    )
  }
  const { week, progress } = props
  const diagnostic = progress.diagnostics[week.id]
  const diagnosticLabel = diagnostic?.completed ? 'Review your placement' : 'Start the placement'
  return (
    <article className="page">
      <p className="eyebrow">
        Week {week.weekNumber} · about {formatEstimatedHours(week.estimatedHours)}
      </p>
      <h1>{week.title}</h1>
      <p className="lede">{week.plainEnglish}</p>
      <p>{week.storyArc}</p>
      <p>
        <a className="button" href={hrefFor({ name: 'diagnostic', weekNumber: week.weekNumber })}>
          {diagnosticLabel}
        </a>
      </p>
      <h2>Lessons</h2>
      <ol className="lesson-list">
        {week.lessons.map((lesson) => {
          const questionCount = lesson.socraticPrompts.length + lesson.spacedReview.length
          return (
            <li key={lesson.id}>
              <a href={hrefFor({ name: 'lesson', weekNumber: week.weekNumber, lessonId: lesson.id })}>
                <span className="lesson-number">{lesson.number}</span>
                <span>
                  <strong>{lesson.title}</strong>
                  <small>{lessonPhase(progress, week, lesson.id, questionCount)}
                    {progress.completedExercises.includes(lesson.exercisePath) && ' · Exercise complete'}</small>
                </span>
              </a>
            </li>
          )
        })}
      </ol>
      <h2>Skill map</h2>
      <SkillMap subskills={week.subskills} evidence={progress.evidence} />
      <p>
        <a href={hrefFor({ name: 'home' })}>All weeks</a>
      </p>
    </article>
  )
}
