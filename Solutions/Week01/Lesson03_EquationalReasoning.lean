/-!
Week 1 · Lesson 3 — Rewrite, calc, symmetry, transitivity
Solution key.
-/

set_option autoImplicit false

namespace Solutions.Week01.Lesson03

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

theorem not_not (b : Bool) : (!(!b)) = b := by
  cases b <;> rfl

theorem and_comm (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem double_add_zero (n : Nat) : double (n + 0) = n + n := by
  calc
    double (n + 0) = double n := by rw [Nat.add_zero]
    _ = n + n := by rfl

theorem eq_symm {α : Type} {a b : α} (h : a = b) : b = a := by
  rw [h]

theorem eq_trans {α : Type} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c := by
  rw [h₁, h₂]

theorem append_step {α : Type} (x : α) (xs : List α) (h : append xs [] = xs) :
    append (x :: xs) [] = x :: xs := by
  calc
    append (x :: xs) [] = x :: append xs [] := by rfl
    _ = x :: xs := by rw [h]

theorem incr_ignores_plus_zero (n : Nat) : incr (some (n + 0)) = some (n + 1) := by
  calc
    incr (some (n + 0)) = incr (some n) := by rw [Nat.add_zero]
    _ = some (n + 1) := by rfl

end Solutions.Week01.Lesson03
