import { useEffect, useState, type ReactNode } from 'react'
import { discoverCourse } from '../courseData'
import { Decoder } from './components/StudyTools'
import { roadmapWeek } from './content/schema'
import { DiagnosticPage } from './components/DiagnosticPage'
import { ExercisePage } from './components/ExercisePage'
import { HomePage } from './components/HomePage'
import { LessonPage } from './components/LessonPage'
import { ProgressPage } from './components/ProgressPage'
import { WeekPage } from './components/WeekPage'
import { loadProgress, saveProgress, type Progress } from './lib/progress'
import { hrefFor, parseRoute, type Route } from './lib/route'

const course = discoverCourse()

function useRoute(): Route {
  const [route, setRoute] = useState<Route>(() => parseRoute(window.location.hash))
  useEffect(() => {
    const onChange = () => {
      setRoute(parseRoute(window.location.hash))
      window.scrollTo(0, 0)
      document.getElementById('main')?.focus({ preventScroll: true })
    }
    window.addEventListener('hashchange', onChange)
    return () => window.removeEventListener('hashchange', onChange)
  }, [])
  return route
}

function Shell({ children }: { children: ReactNode }) {
  return (
    <div className="site">
      <a className="skip" href="#main" onClick={(event) => {
        event.preventDefault()
        document.getElementById('main')?.focus()
      }}>
        Skip to content
      </a>
      <header className="topbar">
        <a className="brand" href={hrefFor({ name: 'home' })}>
          <span className="brand-kicker">Socratic Lean 4</span>
          <span>Building &amp; Verifying MiniVM</span>
        </a>
        <nav>
          <Decoder weeks={course.weeks} />
          <a href={hrefFor({ name: 'home' })}>Course</a>
          <a href={hrefFor({ name: 'progress' })}>Progress</a>
        </nav>
      </header>
      <main id="main" tabIndex={-1}>{children}</main>
      <footer>
        <p>
          Lean 4.37.1 · Replace every <code>sorry</code> in your exercise. CI audits the solution key for unproved assumptions.
        </p>
      </footer>
    </div>
  )
}

function weekByNumber(weekNumber: number) {
  return course.weeks.find((week) => week.weekNumber === weekNumber)
}

export function App() {
  const route = useRoute()
  const [progress, setProgress] = useState<Progress>(() => loadProgress())
  const [stored, setStored] = useState(true)
  useEffect(() => {
    setStored(saveProgress(progress))
  }, [progress])

  let body: ReactNode
  switch (route.name) {
    case 'home':
      body = <HomePage course={course} progress={progress} />
      break
    case 'progress':
      body = <ProgressPage weeks={course.weeks} progress={progress} onProgress={setProgress} />
      break
    case 'missing':
      body = (
        <article className="page">
          <h1>That page is not on the map</h1>
          <p>
            <a href={hrefFor({ name: 'home' })}>Back to the course</a>
          </p>
        </article>
      )
      break
    case 'week':
    case 'diagnostic':
    case 'lesson':
    case 'exercise': {
      const week = weekByNumber(route.weekNumber)
      const roadmap = roadmapWeek(route.weekNumber)
      const error = course.errors.find((item) => item.weekNumber === route.weekNumber)
      if (!week && error && roadmap) {
        body = <WeekPage status="error" roadmap={roadmap} message={error.message} />
        break
      }
      if (!week && roadmap) {
        body = <WeekPage status="upcoming" roadmap={roadmap} />
        break
      }
      if (!week || !roadmap) {
        body = (
          <article className="page">
            <h1>That week is not on the map</h1>
          </article>
        )
        break
      }
      if (route.name === 'week') {
        body = <WeekPage status="ready" week={week} progress={progress} />
        break
      }
      if (route.name === 'diagnostic') {
        body = <DiagnosticPage week={week} progress={progress} onProgress={setProgress} />
        break
      }
      const lesson = week.lessons.find((item) => item.id === route.lessonId)
      if (!lesson) {
        body = (
          <article className="page">
            <h1>That lesson is not in this week</h1>
            <p>
              <a href={hrefFor({ name: 'week', weekNumber: week.weekNumber })}>Back to week {week.weekNumber}</a>
            </p>
          </article>
        )
        break
      }
      if (route.name === 'lesson') {
        body = <LessonPage week={week} lesson={lesson} progress={progress} onProgress={setProgress} />
        break
      }
      body = (
        <ExercisePage
          week={week}
          lesson={lesson}
          source={course.exercises[lesson.exercisePath]}
          progress={progress}
          onProgress={setProgress}
        />
      )
      break
    }
    default: {
      const unexpected: never = route
      body = unexpected
    }
  }

  return (
    <Shell>
      {!stored && <p role="alert">Browser storage is unavailable. Export your work from Progress before leaving.</p>}
      <div key={hrefFor(route)}>{body}</div>
    </Shell>
  )
}
