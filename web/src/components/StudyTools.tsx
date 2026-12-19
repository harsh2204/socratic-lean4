import { useState } from 'react'
import type { DecoderEntry, Lesson, WeekFile } from '../content/schema'
import { Collapsible, CollapsibleContent, CollapsibleTrigger } from './ui/collapsible'
import { Dialog, DialogContent, DialogDescription, DialogTitle, DialogTrigger } from './ui/dialog'

function Terms({ entries }: { entries: DecoderEntry[] }) {
  return (
    <dl className="terms">
      {entries.map(({ term, meaning }) => (
        <div key={term}>
          <dt><code>{term}</code></dt>
          <dd>{meaning}</dd>
        </div>
      ))}
    </dl>
  )
}

export function PlainEnglish({ lesson }: { lesson: Lesson }) {
  const { intuition, analogy, trap, decoder } = lesson.explainer
  return (
    <Collapsible className="explainer">
      <CollapsibleTrigger>Plain-English Explainer</CollapsibleTrigger>
      <CollapsibleContent>
        <p>{intuition}</p>
        <h3>Engineering analogy</h3>
        <p>{analogy}</p>
        <h3>Common trap</h3>
        <p>{trap}</p>
        <h3>Symbols &amp; tactics</h3>
        <Terms entries={decoder} />
      </CollapsibleContent>
    </Collapsible>
  )
}

export function Decoder({ weeks }: { weeks: WeekFile[] }) {
  const [query, setQuery] = useState('')
  const search = query.trim().toLowerCase()
  const groups = weeks.map((week) => {
    const entries = week.lessons.flatMap((lesson) => lesson.explainer.decoder)
    return {
      week,
      matches: entries.filter(({ term, meaning }) => `${term} ${meaning}`.toLowerCase().includes(search)),
    }
  }).filter(({ matches }) => matches.length > 0)

  return (
    <Dialog onOpenChange={() => setQuery('')}>
      <DialogTrigger className="decoder-trigger">Symbol &amp; Tactic Decoder</DialogTrigger>
      <DialogContent>
        <DialogTitle>Symbol &amp; Tactic Decoder</DialogTitle>
        <DialogDescription>Look up a symbol, a tactic or a word in its explanation.</DialogDescription>
        <input type="search" aria-label="Search the decoder" placeholder="Try ∀, induction or stack"
          value={query} onChange={(event) => setQuery(event.target.value)} />
        <div className="decoder-results" key={search} tabIndex={0} aria-label="Decoder results" role="region">
          {groups.length === 0 && <p role="status">No matches. Try a shorter term.</p>}
          {groups.map(({ week, matches }) => (
            <section key={week.id}>
              <h3 className="eyebrow">Week {week.weekNumber}</h3>
              <Terms entries={matches} />
            </section>
          ))}
        </div>
      </DialogContent>
    </Dialog>
  )
}

export function ExerciseHints({ lesson }: { lesson: Lesson }) {
  return (
    <section className="exercise-hints" aria-label="Exercise hints">
      {lesson.hints.map(({ level, text }) => (
        <Collapsible key={level}>
          <CollapsibleTrigger>Hint {level}</CollapsibleTrigger>
          <CollapsibleContent>{text}</CollapsibleContent>
        </Collapsible>
      ))}
    </section>
  )
}
