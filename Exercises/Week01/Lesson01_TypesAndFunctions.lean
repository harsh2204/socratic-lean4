/-!
Quick read — Read α as a generic type, A → B as a function and × as a pair. Bool
has true and false. In x :: xs, x is the first item and xs is the rest.

@exercise lesson01
@title Types and Functions
@week 1
@subskill w1.types

Week 1 · Lesson 1 — Types as contracts

The course builds one machine, MiniVM: a tiny verified stack VM and a
compiler pass that targets it. This week does not build the machine.
It trains the reflexes every later proof will use.

A type is a spec the compiler enforces before any test runs.
Predict the type of a term before you read its body. When a file
fails to build, the error is part of the assignment: name the
constructor or the argument the compiler refused.

Hints: `Exercises/Week01/Hints.md` (do not open `Solutions/`).
Each `-- exercise:` block is yours. The `#guard` lines under a
stub are commented so this file builds; uncomment them after your
definition reduces. A failing guard is a counterexample.
-/

set_option autoImplicit false

namespace Exercises.Week01.Lesson01

/-- Swap the two components of a pair. -/
def swapPair {α β : Type} (p : α × β) : β × α :=
  (p.2, p.1)

#guard swapPair (1, true) == (true, 1)
#guard swapPair ("lean", 4) == (4, "lean")

/-
Socratic prompt. `swapPair (1, true)` has type `Bool × Nat`.
The equation `swapPair (1, true) = (1, true)` is not a failing test:
it is ill-typed. Copy the guard outside this block, remove `--` and read the error.
Which side of `==` did the compiler reject?

-- #guard swapPair (1, true) == (1, true)
-/

inductive Traffic where
  | red
  | yellow
  | green
  deriving Repr, BEq, DecidableEq

/-
Socratic prompt. A function on `Traffic` must handle all three constructors.
Copy the definition outside this block and remove the leading `--` markers.
Which input does the compiler still expect?

-- def brokenNext : Traffic → Nat
--   | .red => 0
--   | .green => 1
-/

-- exercise: fst3
/-- The first component of a triple. `(a, b, c)` is `a × (b × c)`. -/
def fst3 {α β γ : Type} (t : α × β × γ) : α :=
  sorry

-- #guard fst3 (1, 2, 3) == 1
-- #guard fst3 ("a", false, 0) == "a"

-- exercise: safeHead
/-- `none` when the list is empty, otherwise `some` of the first element. -/
def safeHead {α : Type} (xs : List α) : Option α :=
  sorry

-- #guard safeHead [1, 2, 3] == some 1
-- #guard safeHead ([] : List Nat) == none

-- exercise: nextLight
/-- Cycle `red → green → yellow → red`. -/
def nextLight : Traffic → Traffic :=
  sorry

-- #guard nextLight .red == .green
-- #guard nextLight .green == .yellow
-- #guard nextLight .yellow == .red

-- exercise: mapOption
/-- Apply `f` only when a value is present. Absence stays absence. -/
def mapOption {α β : Type} (f : α → β) : Option α → Option β :=
  sorry

-- #guard mapOption (· + 1) (some 2) == some 3
-- #guard mapOption (· + 1) (none : Option Nat) == none

-- exercise: select
/-- Keep the elements that satisfy `p`, in order. -/
def select {α : Type} (p : α → Bool) : List α → List α :=
  sorry

-- #guard select (fun n => n % 2 == 0) [1, 2, 3, 4] == [2, 4]
-- #guard select (fun _ => false) [1, 2] == ([] : List Nat)

end Exercises.Week01.Lesson01
