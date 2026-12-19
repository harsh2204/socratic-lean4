export type Route =
  | { name: 'home' }
  | { name: 'progress' }
  | { name: 'missing' }
  | { name: 'week'; weekNumber: number }
  | { name: 'diagnostic'; weekNumber: number }
  | { name: 'lesson'; weekNumber: number; lessonId: string }
  | { name: 'exercise'; weekNumber: number; lessonId: string }

const LESSON_ID = /^[A-Za-z0-9_-]+$/

function weekNumberFrom(segment: string | undefined): number | null {
  if (!segment || !/^[1-6]$/.test(segment)) {
    return null
  }
  return Number(segment)
}

export function parseRoute(hash: string): Route {
  const trimmed = hash.replace(/^#/, '').replace(/\/+$/, '')
  const path = trimmed === '' || trimmed === '/' ? '/' : trimmed.startsWith('/') ? trimmed : `/${trimmed}`
  const parts = path.split('/').filter((part) => part.length > 0)
  if (parts.length === 0) {
    return { name: 'home' }
  }
  if (parts.length === 1 && parts[0] === 'progress') {
    return { name: 'progress' }
  }
  if (parts[0] !== 'week') {
    return { name: 'missing' }
  }
  const weekNumber = weekNumberFrom(parts[1])
  if (weekNumber === null) {
    return { name: 'missing' }
  }
  if (parts.length === 2) {
    return { name: 'week', weekNumber }
  }
  if (parts.length === 3 && parts[2] === 'diagnostic') {
    return { name: 'diagnostic', weekNumber }
  }
  const lessonId = parts[3]
  if (parts.length === 4 && (parts[2] === 'lesson' || parts[2] === 'exercise') && lessonId && LESSON_ID.test(lessonId)) {
    if (parts[2] === 'lesson') {
      return { name: 'lesson', weekNumber, lessonId }
    }
    return { name: 'exercise', weekNumber, lessonId }
  }
  return { name: 'missing' }
}

export function hrefFor(route: Route): string {
  switch (route.name) {
    case 'home':
      return '#/'
    case 'progress':
      return '#/progress'
    case 'missing':
      return '#/missing'
    case 'week':
      return `#/week/${route.weekNumber}`
    case 'diagnostic':
      return `#/week/${route.weekNumber}/diagnostic`
    case 'lesson':
      return `#/week/${route.weekNumber}/lesson/${route.lessonId}`
    case 'exercise':
      return `#/week/${route.weekNumber}/exercise/${route.lessonId}`
    default: {
      const unexpected: never = route
      return unexpected
    }
  }
}
