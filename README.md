# Socratic Lean 4

Build **MiniVM**, a small stack machine, and prove that its compiler preserves the meaning of a program. All six weeks are interactive. Each includes four lessons and an assessment or capstone.

## New to formal proofs?

If you can trace a function, you can start here. No previous proof course is required. Try a question before opening a hint.

**Can a refund always undo a debit?** Imagine a counter that stops at zero. Predict what “subtract one, then add one” does when you start at two. Now start at zero. Which input would you put in a bug report?

That’s the difference between testing and proving. A unit test checks a particular run. A claim beginning with `∀` promises something for every allowed input. One counterexample can break that promise. A proof is a value whose type is the claim, and Lean checks that value against the whole contract. You still have to decide whether the contract says what you meant.

- **Want intuition?** Each week opens with an engineering question. Expand the **Plain-English Explainer** beside a prompt or exercise for an analogy, a trap and the notation in that lesson.
- **Stuck on a symbol?** Open the **Symbol & Tactic Decoder** without leaving your question. Search for `∧`, “and”, `rw` or “rewrite”. In a proof state, look above `⊢` for what you have and after it for what you need.
- **Already know proofs?** Try the placement, skip the optional cards and defend your answers out loud. The site records your own assessment of that defense. Lean checks the proof you write in the exercise.

The toolchain is pinned to `leanprover/lean4:v4.37.1`. The course uses the Lean distribution without Mathlib.

## The six weeks

| Week | Piece of MiniVM | What you practice |
| --- | --- | --- |
| 1 | The reflexes, before the machine exists | Types as specs, propositions as types, `rw` / `calc`, counterexamples |
| 2 | Lists and expression trees | Induction, automation and constant folding |
| 3 | Operand stack, search tree, maps | `Subtype` / `Fin`, structures the machine cannot misuse |
| 4 | The machine | State transitions, a lock protocol, bitvector words, `bv_decide` |
| 5 | The interpreter | `do` notation, `vcgen`, `termination_by` |
| 6 | The compiler pass | A proved lowering into MiniVM bytecode, a small tactic, the capstone |

## Start here

**In the browser.** [Open the course](https://harsh2204.github.io/socratic-lean4/). Open a lesson, answer one question at a time, then open the exercise in the [Lean 4 playground](https://live.lean-lang.org/). Question snippets are excerpts. Some show deliberately broken ideas. Use **Open in Lean 4 Web** on the exercise page for the complete, self-contained file. If the hosted Lean version differs, use the pinned toolchain locally.

**On your machine, or in a GitHub Codespace.** The dev container installs Elan, the pinned toolchain, and the site dependencies.

```sh
git clone https://github.com/harsh2204/socratic-lean4
cd socratic-lean4
lake build
lake test
cd web && npm ci && npm run build
npm run dev
```

Use Node 22.12+ or 24 for the site. `npm run build` runs the course checks, TypeScript and Vite. Run `npm run check` for the content checks alone.

Work in `Exercises/`. Replace each `sorry` and follow the file’s instructions. A successful build can still warn about unfinished exercise proofs. The solution key stays out of the site bundle. Open one exercise hint at a time. [Week 1](Exercises/Week01/Hints.md) also has three hints per marked stub.

Mastery (0 unaware, through 5 can teach it) is stored in the browser. Export it from the Progress page if you want a copy.

## Editing the course

The site discovers the six `content/week0N.json` files and the corresponding `Exercises/Week0N/*.lean` sources. [The runtime schema](web/src/content/schema.ts) and [content checks](web/scripts/check-content.ts) enforce the following rules.

- Keep week IDs, lesson IDs and question IDs stable for saved progress. Every week needs a short `plainEnglish` framing alongside its `storyArc`.
- Each lesson has an `explainer` with `intuition`, `analogy`, `trap` and a nonempty `decoder` list of `{ "term": "…", "meaning": "…" }` entries. The searchable decoder uses these same entries.
- Assign each prompt a `subskillId` from its lesson. Each skill needs practice and a review targeting its exact ID in `fromSubskillId`. Keep the three exercise hints progressively more specific.
- Pair each exercise with a file of the same name under `Solutions/`. The statements must agree. Keep exercises self-contained so the playground can open each file alone.

`lake exe checkAxioms` imports each `Solutions.*` module in its own environment, because the lessons are self-contained and repeat names. It fails if a declaration depends on an axiom other than `propext`, `Classical.choice`, or `Quot.sound`. A module that runs `bv_decide` may also use `Lean.ofReduceBool`, `Lean.trustCompiler`, and the generated `_native.bv_decide` axiom. `sorry` is `sorryAx` and is never allowed. `lake exe checkAxioms --expect-sorry` fails if that detection itself is broken.

## Teaching with it

[`TUTOR_PROMPT.md`](TUTOR_PROMPT.md) is a ready-to-paste Lean 4 tutor. It asks one question at a time, challenges right answers and leaves the proof to the learner.

## Attribution

The course is new prose and new Lean. It is shaped by books you should actually read:

- [*Theorem Proving in Lean 4*](https://lean-lang.org/theorem_proving_in_lean4/)
- [*Functional Programming in Lean*](https://lean-lang.org/functional_programming_in_lean/)
- [*The Natural Number Game*](https://adam.math.hhu.de/#/g/leanprover-community/nng4)
- [*Logical Verification*](https://github.com/lean-forward/logical_verification_2025) (LoVe)
- The [Lean 4 Metaprogramming Book](https://github.com/leanprover-community/lean4-metaprogramming-book), for the tactic-writing lesson
- [*The Mechanics of Proof*](https://hrmacbeth.github.io/math2001/) by Heather Macbeth, as a model of pacing. No text from it is copied here.

The teaching loop — a 0–5 skill map, a diagnostic, one question at a time, a devil's advocate, tiered hints, spaced review — is adapted from Jane Street's [`socratic-tutor` skill](https://github.com/janestreet/agent_skills) (MIT) and the shape of [`learn-ocaml-workshop`](https://github.com/janestreet/learn-ocaml-workshop) (Apache-2.0). Those repositories are not copied into this one.

## License

[MIT](LICENSE). Copyright (c) 2026 Harsh Gupta.
