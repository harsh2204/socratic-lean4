import Std.WP
import Std.Tactic.Do

set_option experimental.vcgen true

open Std.WP

/-!
Quick read — A monad specifies how steps fit together. In do, ← reads a result. ⦃
P ⦄ c ⦃ Q ⦄ says what running c from a state satisfying P must deliver.

# Week 5, Lesson 2 — Monads and `do` notation

MiniVM helpers fail in different ways. `Option` means "no value". `Except`
means "a named error". `StateM` threads the stack without failing. `Id` is the
monad of plain imperative `do` blocks: `mut` variables and `for` loops.

Socratic prompt: for each helper, predict the monad. What should the caller
observe on an empty stack? What should stay unchanged when the call succeeds?

The equational `Option` and `Except` proofs are worked. Replace each `sorry`
with a `vcgen` proof: one for `push`, one for `stackSum`, two for `duplicateTop`.
-/

def underflowMsg : String := "underflow"

def slot (stack : List Nat) (index : Nat) : Option Nat :=
  stack[index]?

theorem slot_head (top : Nat) (rest : List Nat) : slot (top :: rest) 0 = some top := by
  rfl

theorem slot_past_end (stack : List Nat) : slot stack stack.length = none := by
  simp [slot]

def pop (stack : List Nat) : Except String (Nat × List Nat) :=
  match stack with
  | [] => .error underflowMsg
  | top :: rest => .ok (top, rest)

theorem pop_empty : pop [] = .error underflowMsg := by
  rfl

theorem pop_cons (top : Nat) (rest : List Nat) : pop (top :: rest) = .ok (top, rest) := by
  rfl

/-- Functional specification of one checked `add`. The stack is not mutated on failure. -/
def checkedAdd (stack : List Nat) : Except String (List Nat) :=
  match stack with
  | left :: right :: rest => .ok ((left + right) :: rest)
  | _ => .error underflowMsg

theorem checkedAdd_ok (left right : Nat) (rest : List Nat) :
    checkedAdd (left :: right :: rest) = .ok ((left + right) :: rest) := by
  rfl

theorem checkedAdd_empty : checkedAdd [] = .error underflowMsg := by
  rfl

theorem checkedAdd_singleton (value : Nat) : checkedAdd [value] = .error underflowMsg := by
  rfl

def push (value : Nat) : StateM (List Nat) Unit := do
  modify (value :: ·)

theorem push_spec (value : Nat) (stack : List Nat) :
    ⦃ fun state => state = stack ⦄
    push value
    ⦃ fun _ state => state = value :: stack ⦄ := by
  sorry

/-- Sum a list with a mutable accumulator. `Id.run` extracts the pure result. -/
def stackSum (values : List Nat) : Id Nat := do
  let mut accumulator : Nat := 0
  for value in values do
    accumulator := accumulator + value
  return accumulator

theorem stackSum_spec (values : List Nat) :
    ⦃ True ⦄ stackSum values ⦃ fun result => result = values.sum ⦄ := by
  -- Invariant: after `visited`, the accumulator equals `visited.sum`.
  sorry

def duplicateTop : StateM (List Nat) (Except String Unit) := do
  match ← get with
  | [] => return .error underflowMsg
  | top :: rest =>
    set (top :: top :: rest)
    return .ok ()

theorem duplicateTop_ok (top : Nat) (rest : List Nat) :
    ⦃ fun state => state = top :: rest ⦄
    duplicateTop
    ⦃ fun result state => result = .ok () ∧ state = top :: top :: rest ⦄ := by
  sorry

theorem duplicateTop_empty :
    ⦃ fun state => state = [] ⦄
    duplicateTop
    ⦃ fun result state => result = .error underflowMsg ∧ state = [] ⦄ := by
  sorry

def popped (stack : List Nat) : Option (Nat × List Nat) :=
  match pop stack with
  | .ok pair => some pair
  | .error _ => none

def added (stack : List Nat) : Option (List Nat) :=
  match checkedAdd stack with
  | .ok state => some state
  | .error _ => none

def duplicated (stack : List Nat) : Option (List Nat) :=
  match Id.run (duplicateTop.run stack) with
  | (.ok (), state) => some state
  | (.error _, _) => none

#guard slot [7, 8] 0 = some 7
#guard slot [7, 8] 2 = none
#guard popped [] == none
#guard popped [7, 8] == some (7, [8])
#guard added [2, 9] == some [11]
#guard added [2] == none
#guard Id.run ((push 4).run [1, 2]) == ((), [4, 1, 2])
#guard Id.run (stackSum [1, 2, 3, 4]) = 10
#guard Id.run (stackSum []) = 0
#guard duplicated [5] == some [5, 5]
#guard duplicated [] == none
