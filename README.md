# Socratic Lean 4

Building & Verifying MiniVM.

This is a six-week course for a strong engineer who can already program. It starts with the Lean 4 you can hold in your head — types, functions, and proofs that are programs — and ends with **MiniVM**, a formally verified stack machine, plus a compiler pass that emits its bytecode and proves the pass preserves meaning.

Week 1 is interactive. Weeks 2–6 are on the map. A week becomes a full Socratic lesson as soon as its `content/week0N.json` and its `Exercises/` files exist. The site and the Lake project pick them up without a central edit.

The Lean toolchain is pinned to `leanprover/lean4:v4.37.1`. Week 1 depends only on Init, so `lake build` does not fetch Mathlib.

## The six weeks

| Week | Piece of MiniVM | What you practice |
| --- | --- | --- |
| 1 | The reflexes, before the machine exists | Types as specs, propositions as types, `rw` / `calc`, counterexamples |
| 2 | The instruction stream | Induction, and automation (`decide`, `omega`, `grind`) over lists of instructions |
| 3 | Operand stack, code buffer, maps | `Subtype` / `Fin`, structures the machine cannot misuse |
| 4 | The machine | State transitions, a calling protocol, bitvector words, `bv_decide` |
| 5 | The interpreter | `do` notation, `vcgen`, `termination_by` |
| 6 | The compiler pass | A proved lowering into MiniVM bytecode, a small tactic, the capstone |

## Start here

**In the browser.** The course site is published with GitHub Pages from `web/`. Open a lesson, answer one question at a time, then open the exercise in the [Lean 4 playground](https://live.lean-lang.org/). Each exercise file is self-contained: it imports nothing from this repository, so the playground can check it.

**On your machine, or in a GitHub Codespace.** The dev container installs Elan, the pinned toolchain, and the site dependencies.

```sh
git clone https://github.com/harsh2204/socratic-lean4
cd socratic-lean4
lake build
lake exe checkAxioms
cd web && npm ci && npm run dev
```

Work in `Exercises/`. `Solutions/` is the key. The site never loads it.

Mastery (0 unaware, through 5 can teach it) is stored in the browser. Export it from the Progress page if you want a copy.

## How a week plugs in

Do not edit `lakefile.toml` or `web/` to add a week.

- `content/week0N.json` — the week the site renders. The schema is the one Week 1 uses: `weekNumber`, `id` (`"week0N"`), `title`, `subtitle`, `storyArc`, `estimatedHours` (an integer, or a non-empty string such as `"4–6 hours"`), `subskills`, `diagnostic`, `lessons`. Each lesson names `exercisePath`, `solutionPath`, three hints, Socratic prompts (`predict`, `spot-the-flaw`, `counterexample`, `explain-why`), and `spacedReview`.
- `Exercises/Week0N/*.lean` — `sorry` stubs whose types are the specs. No `import` of another course file, so the playground can open the file alone.
- `Solutions/Week0N/*.lean` — the same modules, with the `sorry`s replaced. The axiom audit discovers every `.lean` file under `Solutions/` by walking the directory.

`lakefile.toml` builds both libraries with `globs = ["Exercises.+"]` and `globs = ["Solutions.+"]`. The site loads weeks with `import.meta.glob('../content/week*.json', { eager: true })` and exercise sources with `import.meta.glob('../Exercises/**/*.lean', { query: '?raw', import: 'default', eager: true })`. A missing JSON file stays a roadmap card.

`lake exe checkAxioms` imports each `Solutions.*` module in its own environment, because the lessons are self-contained and repeat names. It fails if a declaration depends on an axiom other than `propext`, `Classical.choice`, or `Quot.sound`. A module that runs `bv_decide` may also use `Lean.ofReduceBool`, `Lean.trustCompiler`, and the generated `_native.bv_decide` axiom. `sorry` is `sorryAx` and is never allowed. `lake exe checkAxioms --expect-sorry` fails if that detection itself is broken.

## Teaching with it

[`TUTOR_PROMPT.md`](TUTOR_PROMPT.md) is a ready-to-paste Lean 4 tutor. It asks one question at a time, objects to right answers, and does not paste the solution key.

## Attribution

The course is new prose and new Lean. It is shaped by books you should actually read:

- [*Theorem Proving in Lean 4*](https://lean-lang.org/theorem_proving_in_lean4/)
- [*Functional Programming in Lean*](https://lean-lang.org/functional_programming_in_lean/)
- [*The Natural Number Game*](https://adam.math.hhu.de/#/g/leanprover-community/nng4)
- [*Logical Verification*](https://github.com/lean-forward/logical_verification_2025) (LoVe)
- The [Lean 4 Metaprogramming Book](https://github.com/leanprover-community/lean4-metaprogramming-book), for where Weeks 5 and 6 are heading
- [*The Mechanics of Proof*](https://hrmacbeth.github.io/math2001/) by Heather Macbeth, as a model of pacing. No text from it is copied here.

The teaching loop — a 0–5 skill map, a diagnostic, one question at a time, a devil's advocate, tiered hints, spaced review — is adapted from Jane Street's [`socratic-tutor` skill](https://github.com/janestreet/agent_skills) (MIT) and the shape of [`learn-ocaml-workshop`](https://github.com/janestreet/learn-ocaml-workshop) (Apache-2.0). Those repositories are not copied into this one.

## License

[MIT](LICENSE). Copyright (c) 2026 Harsh Gupta.
