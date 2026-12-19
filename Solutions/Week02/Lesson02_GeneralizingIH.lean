import Init

/-!
# Week 2 · Lesson 02 — Generalizing the induction hypothesis

A tail-recursive stack reverse keeps the already-reversed prefix in an accumulator.
The recursive call is `revAux (x :: acc) xs`, not `revAux acc xs`.
A naive `induction xs` fixes `acc`, so the hypothesis talks about a call you never make.

`append_nil` and `append_assoc` are the Lesson 01 shape. This file does not import it.
-/

def naiveReverse {α : Type} : List α → List α
  | [] => []
  | x :: xs => naiveReverse xs ++ [x]

/-- Tail-recursive reverse. `acc` is the reversed prefix built so far. -/
def revAux {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAux (x :: acc) xs

def reverseTR {α : Type} (xs : List α) : List α :=
  revAux [] xs

/-- Straight recursion for the spec of the accumulator sum. -/
def stackSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + stackSum xs

/-- Tail-recursive stack sum. The next accumulator is `acc + x`. -/
def sumAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => sumAux (acc + x) xs

def sumTR (xs : List Nat) : Nat :=
  sumAux 0 xs

#guard naiveReverse [1, 2, 3] = [3, 2, 1]
#guard reverseTR [1, 2, 3] = [3, 2, 1]
#guard revAux [0] [1, 2] = [2, 1, 0]
#guard sumAux 10 [1, 2, 3] = 16
#guard sumTR [1, 2, 3] = 6
#guard stackSum [1, 2, 3] = 6

theorem append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons _ xs inductionHypothesis => rw [List.cons_append, inductionHypothesis]

/-
In the cons case the inductive hypothesis is applied to the same `ys` and `zs`.
Nothing extra changes inside the recursive call. Why does this proof *not* need
`generalizing`?
-/
theorem append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons _ xs inductionHypothesis =>
    rw [List.cons_append, List.cons_append, List.cons_append, inductionHypothesis]

/-
Try `induction xs` with `acc` fixed, and look at the cons goal before any rewrite:

  inductionHypothesis : revAux acc xs = naiveReverse xs ++ acc
  ⊢ revAux (x :: acc) xs = naiveReverse xs ++ [x] ++ acc

The hypothesis mentions `acc`. The goal has already moved on to `x :: acc`.
Which binder has to be given back to `induction` so the hypothesis quantifies over it?
-/
theorem revAux_spec {α : Type} (acc xs : List α) :
    revAux acc xs = naiveReverse xs ++ acc := by
  induction xs generalizing acc with
  | nil => rw [revAux, naiveReverse, List.nil_append]
  | cons x xs inductionHypothesis =>
    rw [revAux, naiveReverse, inductionHypothesis (x :: acc)]
    have accumulatorStep : x :: acc = [x] ++ acc := rfl
    rw [accumulatorStep, ← append_assoc]

/-
`reverseTR` is `revAux` started from `[]`.
Which lemma deletes the leftover `++ []`?
-/
theorem reverseTR_eq {α : Type} (xs : List α) :
    reverseTR xs = naiveReverse xs := by
  rw [reverseTR, revAux_spec, append_nil]

/-
`sumAux (acc + x) xs` is the recursive call. A hypothesis that still says `acc`
cannot see it. After `generalizing acc`, the cons case is an appeal to
`Nat.add_assoc`. Why is the association `(acc + x) + stackSum xs = acc + (x + stackSum xs)`?
-/
theorem sumAux_spec (acc : Nat) (xs : List Nat) :
    sumAux acc xs = acc + stackSum xs := by
  induction xs generalizing acc with
  | nil => rw [sumAux, stackSum, Nat.add_zero]
  | cons x xs inductionHypothesis =>
    rw [sumAux, stackSum, inductionHypothesis (acc + x), Nat.add_assoc]
