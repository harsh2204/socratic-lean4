import { Fragment } from 'react'

const KEYWORDS = new Set([
  'def',
  'theorem',
  'lemma',
  'example',
  'inductive',
  'structure',
  'namespace',
  'end',
  'import',
  'open',
  'where',
  'match',
  'with',
  'if',
  'then',
  'else',
  'by',
  'fun',
  'let',
  'have',
  'show',
  'from',
  'intro',
  'exact',
  'rfl',
  'rw',
  'cases',
  'induction',
  'generalizing',
  'revert',
  'generalize',
  'simp',
  'omega',
  'grind',
  'decide',
  'bv_decide',
  'termination_by',
  'decreasing_by',
  'do',
  'vcgen',
  'macro_rules',
  'elab',
  'calc',
  'apply',
  'constructor',
  'sorry',
  'true',
  'false',
  'True',
  'False',
  'Prop',
  'Type',
  'not',
])

type TokenKind = 'comment' | 'string' | 'keyword' | 'sorry' | 'text'

type Token = {
  kind: TokenKind
  text: string
}

export function tokenizeLean(source: string): Token[] {
  const tokens: Token[] = []
  let index = 0
  while (index < source.length) {
    if (source.startsWith('--', index)) {
      const newline = source.indexOf('\n', index)
      const end = newline === -1 ? source.length : newline
      tokens.push({ kind: 'comment', text: source.slice(index, end) })
      index = end
      continue
    }
    if (source.startsWith('/-', index)) {
      const close = source.indexOf('-/', index + 2)
      const end = close === -1 ? source.length : close + 2
      tokens.push({ kind: 'comment', text: source.slice(index, end) })
      index = end
      continue
    }
    const quote = source[index]
    if (quote === '"' || quote === '«') {
      const closing = quote === '"' ? '"' : '»'
      let cursor = index + 1
      while (cursor < source.length && source[cursor] !== closing) {
        cursor += source[cursor] === '\\' ? 2 : 1
      }
      if (cursor < source.length) {
        cursor += 1
      }
      tokens.push({ kind: 'string', text: source.slice(index, cursor) })
      index = cursor
      continue
    }
    const word = source.slice(index).match(/^[A-Za-z_][A-Za-z0-9_']*/)?.[0]
    if (word) {
      const kind: TokenKind = word === 'sorry' ? 'sorry' : KEYWORDS.has(word) ? 'keyword' : 'text'
      tokens.push({ kind, text: word })
      index += word.length
      continue
    }
    tokens.push({ kind: 'text', text: source[index] ?? '' })
    index += 1
  }
  return tokens
}

type LeanCodeProps = {
  source: string
  className?: string
}

export function LeanCode({ source, className }: LeanCodeProps) {
  const tokens = tokenizeLean(source)
  return (
    <pre tabIndex={0} className={className ?? 'code-block'} aria-label={className ? 'Exercise source' : 'Lean excerpt'}>
      <code>
        {tokens.map((token, tokenIndex) => (
          <Fragment key={tokenIndex}>
            {token.kind === 'text' ? token.text : <span className={`tok-${token.kind}`}>{token.text}</span>}
          </Fragment>
        ))}
      </code>
    </pre>
  )
}
