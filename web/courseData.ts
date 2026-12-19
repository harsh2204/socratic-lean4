/// <reference types="vite/client" />

import { parseWeekFile, type WeekFile } from './src/content/schema.ts'

const weekModules = import.meta.glob('../content/week*.json', { eager: true })

const exerciseModules = import.meta.glob('../Exercises/**/*.lean', {
  query: '?raw',
  import: 'default',
  eager: true,
})

export type WeekLoadError = {
  source: string
  weekNumber: number | null
  message: string
}

export type DiscoveredCourse = {
  weeks: WeekFile[]
  errors: WeekLoadError[]
  exercises: Readonly<Record<string, string>>
}

function moduleJson(moduleValue: unknown): unknown {
  if (typeof moduleValue === 'object' && moduleValue !== null && 'default' in moduleValue) {
    return (moduleValue as { default: unknown }).default
  }
  return moduleValue
}

function weekNumberFromSource(source: string): number | null {
  const match = /week(\d+)\.json$/.exec(source)
  if (!match) {
    return null
  }
  const parsed = Number(match[1])
  return Number.isInteger(parsed) ? parsed : null
}

function exerciseKey(globKey: string): string {
  const marker = 'Exercises/'
  const index = globKey.lastIndexOf(marker)
  return index === -1 ? globKey : globKey.slice(index)
}

export function discoverCourse(): DiscoveredCourse {
  const weeks: WeekFile[] = []
  const errors: WeekLoadError[] = []
  const seenWeekNumbers = new Set<number>()
  const sources = Object.keys(weekModules).sort()
  for (const source of sources) {
    const parsed = parseWeekFile(moduleJson(weekModules[source]), source)
    if (!parsed.ok) {
      errors.push({ source, weekNumber: weekNumberFromSource(source), message: parsed.message })
      continue
    }
    if (seenWeekNumbers.has(parsed.week.weekNumber)) {
      errors.push({
        source,
        weekNumber: parsed.week.weekNumber,
        message: `${source} repeats week ${parsed.week.weekNumber}`,
      })
      continue
    }
    seenWeekNumbers.add(parsed.week.weekNumber)
    weeks.push(parsed.week)
  }
  weeks.sort((left, right) => left.weekNumber - right.weekNumber)
  const exercises: Record<string, string> = {}
  for (const [globKey, source] of Object.entries(exerciseModules)) {
    if (typeof source !== 'string') {
      continue
    }
    exercises[exerciseKey(globKey)] = source
  }
  return { weeks, errors, exercises }
}
