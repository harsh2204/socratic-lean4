/-!
Quick read — Use = to state a claim and == to compute a Bool. rw [← h] uses
equality h backwards. In calc, each line explains one change.

@exercise lesson03
@title Equational Reasoning
@week 1
@subskill w1.eq

Week 1 · Lesson 3 — Rewrite, calc, symmetry, transitivity

`rw [h]` replaces the left-hand side of an equality with the
right-hand side. `calc` writes the intermediate terms so a reader
can check each step. On `Bool`, `cases` splits the finite
possibilities and `rfl` closes the ones that compute.

`Nat.add` recurses on the right argument, so `n + 0` reduces to `n`
by computation. `Nat.add_zero` names that fact. With an unknown `n`,
`0 + n` needs an argument such as `Nat.zero_add` or induction.

Hints: `Exercises/Week01/Hints.md`.
-/

set_option autoImplicit false

namespace Exercises.Week01.Lesson03

def double (n : Nat) : Nat :=
  n + n

#guard double 0 == 0
#guard double 3 == 6

def incr : Option Nat → Option Nat
  | none => none
  | some n => some (n + 1)

#guard incr none == none
#guard incr (some 4) == some 5

def append {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys

#guard append [1, 2] [3] == [1, 2, 3]
#guard append ([] : List Nat) [1] == [1]

/-
Break it. `Nat.add_zero` matches an occurrence of `_ + 0`.
Copy the proof outside this block, remove `--` and read
the "rewrite tactic failed" message. Which side of `=` did `rw` look at?

-- theorem rewrite_misses (n : Nat) : n = n := by
--   rw [Nat.add_zero]
-/

-- exercise: not_not
theorem not_not (b : Bool) : (!(!b)) = b := by
  sorry

-- exercise: and_comm
theorem and_comm (a b : Bool) : (a && b) = (b && a) := by
  sorry

-- exercise: double_add_zero
theorem double_add_zero (n : Nat) : double (n + 0) = n + n := by
  sorry

-- exercise: eq_symm
theorem eq_symm {α : Type} {a b : α} (h : a = b) : b = a := by
  sorry

-- exercise: eq_trans
theorem eq_trans {α : Type} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c := by
  sorry

-- exercise: append_step
/-- One cons-step of "appending nil does nothing", assuming it for the tail.
    The general fact needs induction, which is Week 2. -/
theorem append_step {α : Type} (x : α) (xs : List α) (h : append xs [] = xs) :
    append (x :: xs) [] = x :: xs := by
  sorry

-- exercise: incr_ignores_plus_zero
theorem incr_ignores_plus_zero (n : Nat) : incr (some (n + 0)) = some (n + 1) := by
  sorry

end Exercises.Week01.Lesson03
