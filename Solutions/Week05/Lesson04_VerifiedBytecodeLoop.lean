import Std.WP
import Std.Tactic.Do

set_option experimental.vcgen true

open Std.WP

/-!
# Week 5, Lesson 4 — A verified bytecode loop

`exec` is the functional specification of MiniVM: it folds one instruction at a
time and stops at the first underflow. `runCode` is the imperative dispatcher,
a `for` loop in `EStateM` (the same effects as `Except` plus a stack). The gas
meter is a separate `while` whose measure is the gas register.

Socratic prompt: on `add` with a one-element stack, which facts must the error
postcondition mention — the message, the stack, or both? What would a postcondition
that says `state = originalStack` get wrong after a successful `push`?
-/

def underflowMsg : String := "underflow"

inductive Instr where
  | push : Nat → Instr
  | add : Instr
  deriving DecidableEq, Repr

inductive Outcome where
  | ok : List Nat → Outcome
  | underflow : List Nat → Outcome
  deriving DecidableEq, Repr

def exec : List Instr → List Nat → Outcome
  | [], stack => .ok stack
  | .push value :: rest, stack => exec rest (value :: stack)
  | .add :: rest, left :: right :: tail => exec rest ((left + right) :: tail)
  | .add :: _, stack => .underflow stack

/-- Executing a prefix, then the suffix, is executing the concatenation. -/
theorem exec_append (prefixCode suffixCode : List Instr) (stack : List Nat) :
    exec (prefixCode ++ suffixCode) stack =
      match exec prefixCode stack with
      | .ok stack' => exec suffixCode stack'
      | .underflow stack' => .underflow stack' := by
  induction prefixCode generalizing stack with
  | nil => simp [exec]
  | cons instr rest ih =>
    cases instr with
    | push value =>
      simpa [exec] using ih (value :: stack)
    | add =>
      cases stack with
      | nil => simp [exec]
      | cons left restStack =>
        cases restStack with
        | nil => simp [exec]
        | cons right tail =>
          simpa [exec] using ih ((left + right) :: tail)

def applyAdd : EStateM String (List Nat) Unit := do
  match ← get with
  | left :: right :: rest => set ((left + right) :: rest)
  | _ => throw underflowMsg

theorem applyAdd_ok (left right : Nat) (rest : List Nat) :
    ⦃ fun state => state = left :: right :: rest ⦄
    applyAdd
    ⦃ fun _ state => state = (left + right) :: rest ; fun _ _ => False ⦄ := by
  vcgen [applyAdd] with finish (branches := 32) (ematch := 20)

theorem applyAdd_nil :
    ⦃ fun state => state = [] ⦄
    applyAdd
    ⦃ fun _ _ => False ; fun error state => error = underflowMsg ∧ state = [] ⦄ := by
  vcgen [applyAdd] with finish (branches := 32) (ematch := 20)

theorem applyAdd_singleton (value : Nat) :
    ⦃ fun state => state = [value] ⦄
    applyAdd
    ⦃ fun _ _ => False ; fun error state => error = underflowMsg ∧ state = [value] ⦄ := by
  vcgen [applyAdd] with finish (branches := 32) (ematch := 20)

def runCode (code : List Instr) : EStateM String (List Nat) Unit := do
  for instr in code do
    match instr with
    | .push value => modify (value :: ·)
    | .add => applyAdd

theorem runCode_spec (code : List Instr) (stack : List Nat) :
    ⦃ fun state => state = stack ⦄
    runCode code
    ⦃ fun _ state => exec code stack = .ok state
    ; fun error state => error = underflowMsg ∧ exec code stack = .underflow state ⦄ := by
  vcgen [runCode, applyAdd] invariants
    · fun prefixCode suffixCode _ state =>
        exec prefixCode stack = .ok state ∧
          exec (prefixCode ++ suffixCode) stack = exec suffixCode state
  all_goals simp_all [exec, exec_append]

/-- Fuel is a bound on how many instructions may be fetched. -/
theorem runFueled_spec (code : List Instr) (fuel : Nat) (stack : List Nat) :
    ⦃ fun state => state = stack ⦄
    runCode (code.take fuel)
    ⦃ fun _ state => exec (code.take fuel) stack = .ok state
    ; fun error state =>
        error = underflowMsg ∧ exec (code.take fuel) stack = .underflow state ⦄ := by
  exact runCode_spec (code.take fuel) stack

/--
The gas meter. Each iteration pushes `1` and burns one unit of gas.
The invariant is `stack.length + gas = n` from an empty start, and the measure is `gas`.
-/
def pushOnes (count : Nat) : StateM (List Nat) Unit := do
  let mut gas := count
  while gas > 0 do
    gas := gas - 1
    modify (1 :: ·)

theorem pushOnes_spec (count : Nat) :
    ⦃ fun state => state = [] ⦄
    pushOnes count
    ⦃ fun _ state => state.length = count ⦄ := by
  vcgen [pushOnes] invariants
    | inv1 => WhileInvariant.ofInvariantAndBreak
        (fun gas state => state.length + gas = count)
        (fun gas _ => gas = 0)
    | inv2 => .ofMeasure fun gas => gas
    with finish (branches := 64) (ematch := 30)

def ranStack (code : List Instr) (stack : List Nat) : Option (List Nat) :=
  match (runCode code).run stack with
  | .ok () state => some state
  | .error _ _ => none

def ranError (code : List Instr) (stack : List Nat) : Option String :=
  match (runCode code).run stack with
  | .ok _ _ => none
  | .error error _ => some error

#guard exec [.push 1, .push 2, .add] [] == .ok [3]
#guard exec [.add] [1] == .underflow [1]
#guard exec [] [4] == .ok [4]
#guard exec [.push 5, .add] [] == .underflow [5]
#guard ranStack [.push 1, .push 2, .add] [] == some [3]
#guard ranError [.add] [] == some underflowMsg
#guard ranStack [.push 9, .add] [4] == some [13]
#guard (([.push 3, .add] : List Instr).take 1) == [.push 3]
#guard Id.run ((pushOnes 3).run []) == ((), [1, 1, 1])
#guard Id.run ((pushOnes 0).run [7]) == ((), [7])
