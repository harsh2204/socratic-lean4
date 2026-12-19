/**
 * live.lean-lang.org reads the URL hash as `#key=value&...`.
 * `code` is plain source. `codez` is LZ-string `compressToBase64` with
 * trailing `=` stripped. The parser splits on raw `=` and then
 * `decodeURIComponent`s the value, so `encodeURIComponent` is required:
 * it turns `=` into `%3D` and `&` into `%26`.
 *
 * Documented in leanprover-community/lean4web `doc/Usage.md` and
 * `client/src/store/url-converters.ts` (`parseArgs`).
 */
export const LEAN_WEB_ORIGIN = 'https://live.lean-lang.org/'

const GITHUB_BLOB = 'https://github.com/harsh2204/socratic-lean4/blob/main'

export function leanWebUrl(source: string): string {
  return `${LEAN_WEB_ORIGIN}#code=${encodeURIComponent(source)}`
}

/** Mirrors lean4web's `parseArgs` so we can test the hash we generate. */
export function parseLeanWebHash(hash: string): Record<string, string> {
  const args = hash
    .replace('#', '')
    .split('&')
    .map((piece) => piece.split('='))
    .filter((piece) => piece[0])
    .map(([key, value]) => [key, decodeURIComponent(value ?? '')])
  return Object.fromEntries(args)
}

export function githubFileUrl(path: string): string {
  return `${GITHUB_BLOB}/${path}`
}

export async function copyText(text: string): Promise<boolean> {
  try {
    await navigator.clipboard.writeText(text)
    return true
  } catch {
    return false
  }
}
