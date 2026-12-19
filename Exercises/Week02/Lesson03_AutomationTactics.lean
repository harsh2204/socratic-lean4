import Init

/-!
Quick read — Read simp as repeated cleanup, omega as linear arithmetic, decide as
computation and grind as combining facts. What work remains after one unfold?

# Week 2 · Lesson 03 — `simp`, `omega`, `decide`, `grind`

Induction writes the recursive argument. Automation discharges the algebra
once that argument is in scope — if you aim it.

* `simp` rewrites with lemmas tagged `@[simp]`, and with the ones you pass.
  For commutativity, `simp` orders terms to avoid flipping them back and forth.
  Use `rw` to choose a particular swap.
* `omega` solves linear `Nat` arithmetic, including inequalities.
  It does not unfold your definitions.
* `decide` computes a closed decidable goal (`2 + 3 = 5`). It does not prove `∀ n, …`.
* `grind` (Lean 4.37) mixes congruence closure, linear arithmetic, and local hypotheses.
  Pass definitions it cannot see: `grind [double]`.

`simp` uses `propext`. `omega` and `grind` also use `Classical.choice` and `Quot.sound`.
A closed `decide`, and the induction in `stackSum_append`, use none of these.

Replace each `sorry`.
-/

def stackSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + stackSum xs

/-- `double` is invisible to `simp` and `omega` until you unfold it or hand it to `grind`. -/
def double (n : Nat) : Nat :=
  n + n

#guard stackSum [1, 2, 3] = 6
#guard double 4 = 8
#guard stackSum ([1] ++ [2, 3]) = 6

@[simp] theorem stackSum_nil : stackSum [] = 0 := rfl

@[simp] theorem stackSum_cons (x : Nat) (xs : List Nat) :
    stackSum (x :: xs) = x + stackSum xs := rfl

theorem stackSum_append (xs ys : List Nat) :
    stackSum (xs ++ ys) = stackSum xs + stackSum ys := by
  induction xs with
  | nil => rw [List.nil_append, stackSum, Nat.zero_add]
  | cons _ xs inductionHypothesis =>
    rw [List.cons_append, stackSum, stackSum, inductionHypothesis, Nat.add_assoc]

attribute [simp] stackSum_append

/-
`List.append_nil` and `Nat.add_zero` are already `@[simp]`, and so is `stackSum_append`.
What does the nil segment simplify to?
-/
theorem sum_append_nil (xs : List Nat) : stackSum (xs ++ []) = stackSum xs := by
  simp

theorem concrete_sum : stackSum [1, 2, 3] = 6 := by
  decide

/-
Three segments, two associations. Which single tactic fires `stackSum_append` twice
and reassembles the `Nat` sum?
-/
theorem sum_three (xs ys zs : List Nat) :
    stackSum (xs ++ (ys ++ zs)) = stackSum xs + (stackSum ys + stackSum zs) := by
  sorry

/-
Addition is commutative, so this is true, and `simp` will not prove it
(there is no `@[simp]` lemma for `Nat.add_comm`, on purpose).
Which tactic treats `+` as a commutative monoid on `Nat`?
-/
theorem shuffle (a b c : Nat) : (a + b) + c = (c + a) + b := by
  sorry

theorem le_add_right (a b : Nat) : a ≤ a + b := by
  sorry

/-
The hypothesis is the only reason the two sides meet.
`grind` reads local hypotheses. What does it do with `a + b` versus `b + a`?
-/
theorem from_hyp (a b c : Nat) (sumBound : a + b = c) : b + a = c := by
  sorry

/-
`simp [double]` leaves this goal looking like `(n + m) + (n + m) = (m + m) + (n + n)`
and then stops. `omega` cannot see `double`. Which unfold makes the goal linear?
-/
theorem double_add (n m : Nat) : double (n + m) = double m + double n := by
  sorry

/-
`doubleBound` mentions `double`, and `grind` does not unfold `double` by default.
What do you put in the brackets?
-/
theorem grind_double (n m : Nat) (doubleBound : double n = m) : n + n = m := by
  sorry
