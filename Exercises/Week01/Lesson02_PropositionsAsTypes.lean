/-!
Quick read — Curry–Howard means a proof is a value of the claimed type. Read ∧ as
“and”, ∨ as “or”, ¬ as “not” and ↔ as “if and only if”. Above ⊢ are your inputs,
after it is your goal.

@exercise lesson02
@title Propositions as Types
@week 1
@subskill w1.curry

Week 1 · Lesson 2 — Proofs are programs

`Prop` is the universe of specs that are either inhabited by a proof
or empty. A proof of `p → q` is a function from evidence of `p` to
evidence of `q`. `rfl` closes a goal that is already definitionally
equal. `exact` hands over a term of the goal's type. `intro` names
a hypothesis, the same way `fun` names a parameter.

These `#guard` lines check Boolean computation. They do not inhabit a
`Prop`. The compiler checking your proof term is the test for the
theorems below.

Hints: `Exercises/Week01/Hints.md`.
-/

set_option autoImplicit false

namespace Exercises.Week01.Lesson02

#guard (2 + 2 == 4) == true
#guard (!false) == true

-- A `def`, not a `theorem`: the type is the spec and the body is a program.
set_option linter.defProp false in
def andIntro (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  And.intro hp hq

#check andIntro

/-
Socratic prompt. `andIntro p q` has type `(hp : p) → (hq : q) → p ∧ q`.
That is a function type. What argument is missing if you try to
`exact` a proof of `p` at a goal of `p ∧ q`?

Break it. Copy the lines outside this block and remove `--`.
What does `True.intro` prove, and what does the goal demand?

-- theorem bogus : True ∧ False := by
--   exact True.intro
-/

-- exercise: eqRefl
theorem eqRefl (n : Nat) : n = n := by
  sorry

-- exercise: exactDemo
theorem exactDemo (p : Prop) (hp : p) : p := by
  sorry

-- exercise: modusPonens
theorem modusPonens (p q : Prop) (hpq : p → q) (hp : p) : q := by
  sorry

-- exercise: andSwap
theorem andSwap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  sorry

-- exercise: curry
theorem curry (p q r : Prop) (h : p ∧ q → r) (hp : p) (hq : q) : r := by
  sorry

-- exercise: uncurry
theorem uncurry (p q r : Prop) (h : p → q → r) (hpq : p ∧ q) : r := by
  sorry

-- exercise: falseElim
/-- From a proof of `False` you can build a proof of anything. -/
theorem falseElim (p : Prop) (h : False) : p := by
  sorry

-- exercise: notFalse
/-- `¬False` is `False → False`. -/
theorem notFalse : ¬False := by
  sorry

-- exercise: fstOfAnd
theorem fstOfAnd (p q : Prop) (h : p ∧ q) : p := by
  sorry

end Exercises.Week01.Lesson02
