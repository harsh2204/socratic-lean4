/-!
Quick read — termination_by names a quantity that cannot shrink forever.
decreasing_by proves each recursive call shrinks it. Halting and finding the right
result are separate promises.

# Week 5, Lesson 1 — Termination proofs

An unbounded jump can run forever. Lean accepts a total recursive
definition when every call is justified by structural recursion
or by a well-founded measure (`termination_by`, proved with `decreasing_by`).

Socratic prompt, before you read on: for each definition below, predict whether
Lean accepts it with no annotation, demands a measure, or must reject it
because the measure does not decrease.

`codeLen` and `bsearch` are worked examples. Replace every `sorry`: the GCD
decrease, the constant measure on `countdown`, and the gas measure on `runFuel`.
-/

inductive Instr where
  | push : Nat → Instr
  | add : Instr
  deriving DecidableEq, Repr

/-- Structural recursion on the code list. The tail is a subterm, so no measure is required. -/
def codeLen : List Instr → Nat
  | [] => 0
  | _ :: rest => codeLen rest + 1

theorem codeLen_nil : codeLen [] = 0 := by
  rfl

theorem codeLen_cons (i : Instr) (rest : List Instr) : codeLen (i :: rest) = codeLen rest + 1 := by
  rfl

/-- Euclidean algorithm. `b` is the measure; the remainder is strictly smaller. -/
def gcd (a b : Nat) : Nat :=
  if b = 0 then
    a
  else
    gcd b (a % b)
termination_by b
decreasing_by
  -- Which lemma says `a % b < b` once `b ≠ 0`?
  sorry

theorem gcd_zero (a : Nat) : gcd a 0 = a := by
  sorry

/--
The recursion is structural, but the measure below does not decrease.
Delete it, or replace it with a measure that falls. `decreasing_by sorry`
hides the bug; it is not a repair.
-/
def countdown (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countdown k
termination_by 0
decreasing_by
  sorry

theorem countdown_zero : countdown 0 = 0 := by
  sorry

theorem countdown_succ (k : Nat) : countdown (k + 1) = countdown k := by
  sorry

/--
Binary search, measured by the width of the window.
Termination does not need the list to be sorted. Correctness does.
-/
def bsearch (xs : List Nat) (target lo hi : Nat) : Option Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match xs[mid]? with
    | none => none
    | some value =>
      if value = target then
        some mid
      else if value < target then
        bsearch xs target (mid + 1) hi
      else
        bsearch xs target lo mid
  else
    none
termination_by hi - lo

theorem bsearch_empty_window (xs : List Nat) (target lo : Nat) :
    bsearch xs target lo lo = none := by
  simp [bsearch]

/-- One MiniVM step that always burns one unit of gas, then folds the stack if it can. -/
def stepAdd (gas : Nat) (stack : List Nat) : Nat × List Nat :=
  if gas = 0 then
    (gas, stack)
  else
    let stack' :=
      match stack with
      | a :: b :: rest => (a + b) :: rest
      | other => other
    (gas - 1, stack')

/-- Fuel-bounded execution. The measure is the gas register, not the program counter. -/
def runFuel (gas : Nat) (stack : List Nat) : List Nat :=
  if gas = 0 then
    stack
  else
    let stack' :=
      match stack with
      | left :: right :: rest => (left + right) :: rest
      | other => other
    runFuel (gas - 1) stack'
termination_by gas
decreasing_by
  -- The recursive call is `runFuel (gas - 1)`. Why is that smaller?
  sorry

theorem runFuel_zero (stack : List Nat) : runFuel 0 stack = stack := by
  sorry

/-!
A non-terminating stepper, rejected if you delete `sorry` and leave the call:

```
def forever (n : Nat) : Nat := forever (n + 1)
termination_by n
```

The obligation is `n + 1 < n`. That goal is false. `decreasing_by sorry` would
silence the checker and hide an infinite loop. Repair the call, or pick a
measure that really falls.
-/

#guard codeLen [.push 1, .add, .push 2] = 3
#guard gcd 21 14 = 7
#guard gcd 8 0 = 8
#guard countdown 4 = 0
#guard bsearch [1, 3, 4, 8, 9] 4 0 5 = some 2
#guard bsearch [1, 3, 4, 8, 9] 7 0 5 = none
-- Unsorted: 2 is present, but the right half never looks back. Termination still holds.
#guard bsearch [2, 1] 2 0 2 = none
#guard stepAdd 2 [3, 4, 5] == (1, [7, 5])
#guard runFuel 0 [9] = [9]
#guard runFuel 2 [3, 4, 5] = [12]
