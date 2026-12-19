/-!
Quick read — ∀ means “for every input” and ∃ means “there is a witness”. A single
failing input defeats a ∀. Nat subtraction clips at zero.

@exercise lesson04
@title Specs and Counterexamples
@week 1
@subskill w1.specs

Week 1 · Lesson 4 — A spec can be wrong

A concrete `#guard` checks one input. A theorem with `∀` can cover them all.
When a proposed spec is false, do not prove it: inhabit its negation.
One input where the two sides differ is a counterexample, and
`cases` on the resulting impossible equality (`1 = 0`) closes the proof.

The evaluator and the counter below are given. The claims are yours.
Predict, on paper, what `step 0 .dec` is before you uncomment a guard.

Hints: `Exercises/Week01/Hints.md`.
-/

set_option autoImplicit false

namespace Exercises.Week01.Lesson04

inductive Expr where
  | num : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving Repr, BEq, DecidableEq

def eval : Expr → Nat
  | .num n => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

#guard eval (.add (.num 2) (.num 3)) == 5
#guard eval (.mul (.num 4) (.num 0)) == 0
#guard eval (.mul (.num 1) (.num 1)) == 1

/-- Right-add of a literal zero. This optimization is sound. -/
def addZero (e : Expr) : Expr :=
  .add e (.num 0)

#guard eval (addZero (.num 7)) == 7

inductive Cmd where
  | inc
  | dec
  | reset
  deriving Repr, BEq, DecidableEq

/-- `dec` saturates at zero. `inc` never does. -/
def step (n : Nat) : Cmd → Nat
  | .inc => n + 1
  | .dec => n - 1
  | .reset => 0

#guard step 0 .dec == 0
#guard step 3 .dec == 2
#guard step (step 0 .dec) .inc == 1
#guard step (step 4 .inc) .dec == 4

/-
Socratic prompt. A reviewer writes the spec
`∀ n, step (step n .dec) .inc = n` and points at the guard for `4`
as evidence. Which part of "for all n" did a single guard not cover?
-/

-- exercise: addZero_sound
theorem addZero_sound (e : Expr) : eval (addZero e) = eval e := by
  sorry

-- exercise: mulOne_not_addSelf
/-- "Multiplying by one is the same as adding a value to itself." It is not. -/
theorem mulOne_not_addSelf :
    ¬ (∀ e, eval (.mul e (.num 1)) = eval (.add e e)) := by
  sorry

-- exercise: dec_inc_not_id
theorem dec_inc_not_id :
    ¬ (∀ n, step (step n .dec) .inc = n) := by
  sorry

-- exercise: inc_dec_id
/-- The repaired spec: increment does not saturate, so decrement undoes it. -/
theorem inc_dec_id (n : Nat) : step (step n .inc) .dec = n := by
  sorry

end Exercises.Week01.Lesson04
