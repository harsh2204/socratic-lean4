import Std.WP
import Std.Tactic.Do

set_option experimental.vcgen true

open Std.WP

/-!
# Week 5 assessment — fuel, state, and a verified loader

Three obligations from the same MiniVM shift:

1. A fuel counter must be accepted by `termination_by`, not by `sorry`.
2. A stateful `do` pass must meet its loop invariant under `vcgen`.
3. Loading a push-sequence must match the functional specification, and `add`
   must report underflow without dropping a successful prefix.

Socratic prompt: the fuel counter recurses on `n - 1`. Which measure decreases,
`n` or `n + 1`? What one-step invariant makes the loader's stack equal to
`prefix.reverse ++ stack`?
-/

def underflowMsg : String := "underflow"

def fuelCount (fuel : Nat) : Nat :=
  if h : fuel = 0 then
    0
  else
    fuelCount (fuel - 1) + 1
termination_by fuel
decreasing_by
  have fuelPos : 0 < fuel := Nat.pos_of_ne_zero h
  exact Nat.sub_lt fuelPos (by decide)

theorem fuelCount_zero : fuelCount 0 = 0 := by
  simp [fuelCount]

theorem fuelCount_eq (fuel : Nat) : fuelCount fuel = fuel := by
  induction fuel with
  | zero => simp [fuelCount]
  | succ n ih =>
    simp [fuelCount, ih]

inductive Op where
  | push : Nat → Op
  | add : Op
  deriving DecidableEq, Repr

def step (op : Op) (stack : List Nat) : Except String (List Nat) :=
  match op with
  | .push value => .ok (value :: stack)
  | .add =>
    match stack with
    | left :: right :: rest => .ok ((left + right) :: rest)
    | _ => .error underflowMsg

theorem step_push (value : Nat) (stack : List Nat) :
    step (.push value) stack = .ok (value :: stack) := by
  rfl

theorem step_add_ok (left right : Nat) (rest : List Nat) :
    step .add (left :: right :: rest) = .ok ((left + right) :: rest) := by
  rfl

theorem step_add_underflow : step .add [1] = .error underflowMsg := by
  rfl

/-- Sum the values a loader just pushed, with an explicit prefix invariant. -/
def sumPushed (values : List Nat) : Id Nat := do
  let mut accumulator : Nat := 0
  for value in values do
    accumulator := accumulator + value
  return accumulator

theorem sumPushed_spec (values : List Nat) :
    ⦃ True ⦄ sumPushed values ⦃ fun result => result = values.sum ⦄ := by
  vcgen [sumPushed] invariants
    · fun visited _ accumulator => accumulator = visited.sum
    with finish

def loadPushes (values : List Nat) : StateM (List Nat) Unit := do
  for value in values do
    modify (value :: ·)

theorem loadPushes_spec (values : List Nat) (stack : List Nat) :
    ⦃ fun state => state = stack ⦄
    loadPushes values
    ⦃ fun _ state => state = values.reverse ++ stack ⦄ := by
  vcgen [loadPushes] invariants
    · fun visited _ _ state => state = visited.reverse ++ stack
    with finish (branches := 64) (ematch := 40)

def applyAdd : EStateM String (List Nat) Unit := do
  match ← get with
  | left :: right :: rest => set ((left + right) :: rest)
  | _ => throw underflowMsg

theorem applyAdd_ok (left right : Nat) (rest : List Nat) :
    ⦃ fun state => state = left :: right :: rest ⦄
    applyAdd
    ⦃ fun _ state => state = (left + right) :: rest ; fun _ _ => False ⦄ := by
  vcgen [applyAdd] with finish (branches := 32) (ematch := 20)

theorem applyAdd_underflow :
    ⦃ fun state => state = [] ⦄
    applyAdd
    ⦃ fun _ _ => False ; fun error state => error = underflowMsg ∧ state = [] ⦄ := by
  vcgen [applyAdd] with finish (branches := 32) (ematch := 20)

def stepped (op : Op) (stack : List Nat) : Option (List Nat) :=
  match step op stack with
  | .ok state => some state
  | .error _ => none

def added (stack : List Nat) : Option (List Nat) :=
  match (applyAdd).run stack with
  | .ok () state => some state
  | .error _ _ => none

#guard fuelCount 0 = 0
#guard fuelCount 6 = 6
#guard stepped (.push 4) [1] == some [4, 1]
#guard stepped .add [2, 3, 4] == some [5, 4]
#guard stepped .add [] == none
#guard Id.run (sumPushed [3, 1, 4]) = 8
#guard Id.run ((loadPushes [1, 2, 3]).run [9]) == ((), [3, 2, 1, 9])
#guard added [2, 5] == some [7]
#guard added [2] == none
