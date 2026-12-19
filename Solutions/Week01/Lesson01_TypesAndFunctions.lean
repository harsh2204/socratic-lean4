/-!
Week 1 · Lesson 1 — Types as contracts
Solution key. Every `#guard` below is active.
-/

set_option autoImplicit false

namespace Solutions.Week01.Lesson01

def swapPair {α β : Type} (p : α × β) : β × α :=
  (p.2, p.1)

#guard swapPair (1, true) == (true, 1)
#guard swapPair ("lean", 4) == (4, "lean")

inductive Traffic where
  | red
  | yellow
  | green
  deriving Repr, BEq, DecidableEq

def fst3 {α β γ : Type} (t : α × β × γ) : α :=
  t.1

#guard fst3 (1, 2, 3) == 1
#guard fst3 ("a", false, 0) == "a"

def safeHead {α : Type} (xs : List α) : Option α :=
  match xs with
  | [] => none
  | x :: _ => some x

#guard safeHead [1, 2, 3] == some 1
#guard safeHead ([] : List Nat) == none

def nextLight : Traffic → Traffic
  | .red => .green
  | .green => .yellow
  | .yellow => .red

#guard nextLight .red == .green
#guard nextLight .green == .yellow
#guard nextLight .yellow == .red

def mapOption {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some a => some (f a)

#guard mapOption (· + 1) (some 2) == some 3
#guard mapOption (· + 1) (none : Option Nat) == none

def select {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if p x then x :: select p xs else select p xs

#guard select (fun n => n % 2 == 0) [1, 2, 3, 4] == [2, 4]
#guard select (fun _ => false) [1, 2] == ([] : List Nat)

end Solutions.Week01.Lesson01
