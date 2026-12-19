import Std.WP
import Std.Tactic.Do

set_option experimental.vcgen true

open Std.WP

/-!
Quick read — A weakest precondition (wp) asks what has to hold before a command to
guarantee its result. vcgen generates proof goals. Think about an empty prefix
first.

# Week 5, Lesson 3 — Loop invariants with `vcgen`

A `for` loop is correct when one predicate is true before the loop, true after
every iteration, and strong enough to imply the postcondition when the loop
ends. `vcgen` turns that predicate into verification conditions. `with finish`
asks `grind` to discharge them.

Socratic prompt: the accumulator starts at 0. After the prefix `visited` has been
consumed, what must be true of `acc`? Test your answer on `[]` and on a one-element
prefix before you trust it for the whole array.

`sumArray_spec` is the worked `vcgen … invariants … with finish` proof.
Replace the three `sorry`s with invariants of the same shape.
-/

def sumArray (values : Array Nat) : Id Nat := do
  let mut accumulator : Nat := 0
  for value in values do
    accumulator := accumulator + value
  return accumulator

theorem sumArray_spec (values : Array Nat) :
    ⦃ True ⦄ sumArray values ⦃ fun result => result = values.toList.sum ⦄ := by
  vcgen [sumArray] invariants
    · fun visited _ accumulator => accumulator = visited.sum
    with finish

def listMax (values : List Nat) : Id Nat := do
  let mut best : Nat := 0
  for value in values do
    if best < value then
      best := value
  return best

theorem listMax_spec (values : List Nat) :
    ⦃ True ⦄ listMax values ⦃ fun result => ∀ value, value ∈ values → value ≤ result ⦄ := by
  -- Starting at 0, `best` is an upper bound of the visited prefix. Why is `>` the wrong test?
  sorry

/-- Linear scan. `hit = true` exactly when the target has already been seen. -/
def contains (values : List Nat) (target : Nat) : Id Bool := do
  let mut hit := false
  for value in values do
    if value = target then
      hit := true
  return hit

theorem contains_spec (values : List Nat) (target : Nat) :
    ⦃ True ⦄ contains values target ⦃ fun result => result = true ↔ target ∈ values ⦄ := by
  sorry

/-- Stack accumulator: each pushed value is consed, so the prefix comes out reversed. -/
def loadStack (values : List Nat) : StateM (List Nat) Unit := do
  for value in values do
    modify (value :: ·)

theorem loadStack_spec (values : List Nat) (stack : List Nat) :
    ⦃ fun state => state = stack ⦄
    loadStack values
    ⦃ fun _ state => state = values.reverse ++ stack ⦄ := by
  -- Cons pushes to the front. What does the visited prefix look like on the stack?
  sorry

#guard Id.run (sumArray #[1, 2, 3, 4]) = 10
#guard Id.run (sumArray (#[] : Array Nat)) = 0
#guard Id.run (listMax []) = 0
#guard Id.run (listMax [1, 7, 3]) = 7
#guard Id.run (contains [4, 7, 7] 7) = true
#guard Id.run (contains [4, 7] 9) = false
#guard Id.run ((loadStack [1, 2, 3]).run []) == ((), [3, 2, 1])
#guard Id.run ((loadStack [8]).run [1]) == ((), [8, 1])
