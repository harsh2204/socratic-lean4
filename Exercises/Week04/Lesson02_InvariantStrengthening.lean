/-!
Quick read — A counterexample to induction breaks the step argument. It might
never occur in a real run. Which fact about the two registers is missing?

# Week 4, Lesson 2 — Invariant strengthening

The boot firmware counts to `bootFuel` by stepping `pc` and `acc` together.
The manual's safety claim is `acc ≤ bootFuel`. That claim is *true of every
reachable state* and still *not an inductive invariant*.

An inductive invariant `Inv` must satisfy two things:

1. `Inv` holds of the initial state.
2. If `Inv` holds of an *arbitrary* state (reachable or not) and that state
   steps, `Inv` holds of the successor.

A counterexample to induction (CTI) is a state that satisfies the property
and whose successor does not. CTIs are usually unreachable. That is why a
property can be safe without being inductive. The repair is a stronger
property that rules the CTIs out and still implies the property you wanted.
-/

namespace Week04.Lesson02

/-- How far the boot firmware is allowed to count. -/
def bootFuel : Nat := 10

/-- Boot state. `pc` is the loop index; `acc` is the charge register. -/
structure BootState where
  pc : Nat
  acc : Nat
  deriving DecidableEq, Repr

def bootInit : BootState := { pc := 0, acc := 0 }

/-- Increment both registers while `pc` is still in range; otherwise stutter. -/
def bootStep (state : BootState) : BootState :=
  if state.pc < bootFuel then
    { pc := state.pc + 1, acc := state.acc + 1 }
  else
    state

def runBoot : Nat → BootState → BootState
  | 0, state => state
  | steps + 1, state => runBoot steps (bootStep state)

#guard runBoot bootFuel bootInit = { pc := bootFuel, acc := bootFuel }
#guard runBoot (bootFuel + 3) bootInit = { pc := bootFuel, acc := bootFuel }
#guard bootStep { pc := 0, acc := bootFuel } = { pc := 1, acc := bootFuel + 1 }
#guard decide (¬ (bootFuel + 1 ≤ bootFuel))

inductive Reachable : BootState → Prop where
  | init : Reachable bootInit
  | step {state : BootState} : Reachable state → Reachable (bootStep state)

/-- The guard talks about `pc`, so this bound really is inductive. -/
def PcBound (state : BootState) : Prop := state.pc ≤ bootFuel

/-- The property the manual asked for. True on reachable states, not inductive. -/
def AccSafe (state : BootState) : Prop := state.acc ≤ bootFuel

/-- A counterexample to induction: safe now, unsafe after one step. -/
def IsCTI (state : BootState) : Prop := AccSafe state ∧ ¬ AccSafe (bootStep state)

/--
Coupling that *is* inductive. The firmware moves the two registers together,
so on the reachable fragment they are equal, and `pc` never passes the fuel.
-/
def Coupled (state : BootState) : Prop :=
  state.pc = state.acc ∧ state.pc ≤ bootFuel

theorem pcBound_step (state : BootState) (hBound : PcBound state) : PcBound (bootStep state) := by
  sorry

theorem pcBound_reachable (state : BootState) (hReach : Reachable state) : PcBound state := by
  sorry

/--
Socratic prompt (counterexample). Find a state, not a reachable one, where `AccSafe` holds and fails after one `bootStep`.
-/
theorem accSafe_has_cti : ∃ state, IsCTI state := by
  sorry

/--
Socratic prompt (spot-the-flaw). A proof of `∀ state, AccSafe state → AccSafe (bootStep state)`
would mean there is no CTI. You just built one. Turn that witness into a negation.
-/
theorem not_accSafe_inductive : ¬ ∀ state, AccSafe state → AccSafe (bootStep state) := by
  sorry

theorem coupled_init : Coupled bootInit := by
  sorry

/--
Socratic prompt (explain-why). `pc = acc` fails on the CTI above (`0 = bootFuel` is false).
Why does every state that *does* satisfy `Coupled` step to another such state,
including the state where `pc` has already hit `bootFuel`?
-/
theorem coupled_step (state : BootState) (hInv : Coupled state) : Coupled (bootStep state) := by
  sorry

theorem coupled_reachable (state : BootState) (hReach : Reachable state) : Coupled state := by
  sorry

theorem coupled_implies_accSafe (state : BootState) (hInv : Coupled state) : AccSafe state := by
  sorry

/-- The manual's claim, proved by the strengthened invariant rather than by itself. -/
theorem accSafe_reachable (state : BootState) (hReach : Reachable state) : AccSafe state := by
  sorry

/--
Every CTI is unreachable. That is the gap between "true on reachable states"
and "inductive": induction quantifies over states the machine will never enter.
-/
theorem reachable_not_cti (state : BootState) (hReach : Reachable state) : ¬ IsCTI state := by
  sorry

end Week04.Lesson02
