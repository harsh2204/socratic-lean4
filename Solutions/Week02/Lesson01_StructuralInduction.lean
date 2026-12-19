import Init

/-!
# Week 2 · Lesson 01 — Structural Induction

MiniVM's stack is a `List`, and its literals are `Nat`.
Both types are defined by recursion, so a law about them is a proof by induction:
the base case is the `0` / `[]` branch of the function, and the step is the
`succ` / `::` branch.

`Nat.add` recurses on its second argument (`brecOn`).
`n + 0` reduces. `0 + n` does not, until you induct on `n`.
-/

/-- Sum of a stack segment. The cons branch is `x` pushed under the sum of the tail. -/
def stackSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + stackSum xs

#guard stackSum [] = 0
#guard stackSum [1, 2, 3] = 6
#guard stackSum ([1, 2] ++ [3]) = 6
#guard ([1, 2, 3] ++ ([] : List Nat)).length = 3
#guard (0 + 4 = 4)

/-
`0 + n` does not reduce when `n` is a variable.
Which argument does addition recurse on, so which case is definitionally `rfl`?
-/
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis => rw [Nat.add_succ, inductionHypothesis]

/-
`(n + 1) + m` recurses in `m`, not in the already-computed `n + 1`.
Which variable do you induct on? After `Nat.add_succ` and the hypothesis,
what is left for `rfl`?
-/
theorem succ_add (n m : Nat) : n + 1 + m = n + m + 1 := by
  induction m with
  | zero => rfl
  | succ m inductionHypothesis =>
    rw [Nat.add_succ, inductionHypothesis]
    rfl

/-
Associativity is the reason two stack segments can be summed in either grouping.
`a + b + c` recurses on `c`. What is the inductive hypothesis, in words?
-/
theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c inductionHypothesis =>
    rw [Nat.add_succ, inductionHypothesis, Nat.add_succ, Nat.add_succ]

/-
`[] ++ xs` reduces to `xs`. `xs ++ []` does not.
Which list do you induct on, and what does the cons step say about `::` and `++`?
-/
theorem append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons _ xs inductionHypothesis => rw [List.cons_append, inductionHypothesis]

/-
Pushing `x` onto `xs ++ ys` grows the length by one on both sides of the equation.
You already proved how `+ 1` moves past a sum. Which lemma slides it across `ys.length`?
-/
theorem length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, zero_add]
  | cons _ xs inductionHypothesis =>
    rw [List.cons_append, List.length_cons, List.length_cons, inductionHypothesis, ← succ_add]

/-
The sum of two stack segments is the sum of the sums.
The nil case needs `zero_add`. The cons case needs `add_assoc`.
Why is the induction on `xs`, the list `stackSum` recurses on, rather than on `ys`?
-/
theorem stackSum_append (xs ys : List Nat) :
    stackSum (xs ++ ys) = stackSum xs + stackSum ys := by
  induction xs with
  | nil => rw [List.nil_append, stackSum, zero_add]
  | cons _ xs inductionHypothesis =>
    rw [List.cons_append, stackSum, stackSum, inductionHypothesis, add_assoc]
