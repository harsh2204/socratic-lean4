/-!
Quick read — Read Reachable as a log of how you got here. To prove safety, check
boot and show that one legal move keeps the guarantee.

# Week 4, Lesson 1 — Transition systems

MiniVM's fetch–execute loop is a state machine. This file fixes the vocabulary
used for the rest of the week:

* `Config` — a snapshot of the accumulator core
* `step` — one deterministic transition
* `Reachable` — the states a real execution can arrive at
* `SysStep` — a scheduler that may either retire an instruction or tick the clock

A property is a *safety* property when it holds of every reachable state.
The proofs here are the ones that really are inductive: the program counter
never runs past the program, and a halted core stays halted. Lesson 2 is about
a safety property that is true but *not* inductive.

Socratic prompts sit in the doc-comments. Answer the question, then write the proof.

The solution audit checks the axioms used by completed proofs. Every
remaining exercise placeholder still relies on `sorryAx`.
-/

namespace Week04.Lesson01

/-- Opcodes of the accumulator core. -/
inductive Op where
  | nop
  | add (immediate : Nat)
  | halt
  deriving DecidableEq, Repr

/-- One snapshot of the core. -/
structure Config where
  pc : Nat
  acc : Nat
  halted : Bool
  deriving DecidableEq, Repr

/-- The core boots at program counter 0 with a zero accumulator. -/
def init : Config := { pc := 0, acc := 0, halted := false }

/-- One fetch–execute step. A halted core is a fixed point. -/
def step (program : List Op) (config : Config) : Config :=
  if config.halted then
    config
  else
    match program[config.pc]? with
    | none => { config with halted := true }
    | some .nop => { config with pc := config.pc + 1 }
    | some (.add immediate) =>
        { pc := config.pc + 1, acc := config.acc + immediate, halted := false }
    | some .halt => { config with halted := true }

/-- Sample firmware: add 2, add 3, halt. -/
def sampleProgram : List Op := [.add 2, .add 3, .halt]

/-- Run `steps` transitions, stepping after the recursive call. -/
def run (program : List Op) (steps : Nat) (config : Config) : Config :=
  match steps with
  | 0 => config
  | steps + 1 => step program (run program steps config)

#guard step sampleProgram init = { pc := 1, acc := 2, halted := false }
#guard step sampleProgram (step sampleProgram init) = { pc := 2, acc := 5, halted := false }
#guard run sampleProgram 3 init = { pc := 2, acc := 5, halted := true }
#guard run sampleProgram 4 init = run sampleProgram 3 init

/--
Socratic prompt (predict). Once `halted` is true, what does the next step do to `pc` and `acc`?
-/
theorem step_id_of_halted (program : List Op) (config : Config) (h : config.halted = true) :
    step program config = config := by
  sorry

/--
Socratic prompt (explain-why). The accumulator never decreases, on *every*
program, not just `sampleProgram`. Which opcodes can change `acc`, and in which direction?
-/
theorem acc_step_le (program : List Op) (config : Config) :
    config.acc ≤ (step program config).acc := by
  sorry

/-- The program counter never moves backwards. -/
theorem pc_step_le (program : List Op) (config : Config) :
    config.pc ≤ (step program config).pc := by
  sorry

/--
A successful fetch only happens at an index that exists.
Same shape as a Week 2 structural induction on a list.
-/
theorem fetch_index_lt : (program : List Op) → (index : Nat) → (op : Op) →
    program[index]? = some op → index < program.length := by
  sorry

/--
Socratic prompt (explain-why). `pc ≤ program.length` mentions the program counter,
which is exactly the register the step function cases on. Why does that make the
bound survive a step that *increments* `pc`?
-/
theorem pc_step_bounded (program : List Op) (config : Config)
    (hBound : config.pc ≤ program.length) :
    (step program config).pc ≤ program.length := by
  sorry

/-- States the core can actually reach, starting from `init`. -/
inductive Reachable (program : List Op) : Config → Prop where
  | init : Reachable program init
  | step {config : Config} : Reachable program config → Reachable program (step program config)

/-- Safety: pc can reach the end of the program but cannot go past it. -/
theorem reachable_pc_bounded (program : List Op) (config : Config)
    (hReach : Reachable program config) : config.pc ≤ program.length := by
  sorry

/--
Socratic prompt (predict). Build the derivation, don't just compute.
After three steps of `sampleProgram`, which `Reachable` constructors did you use?
-/
theorem sample_reaches_halt :
    Reachable sampleProgram { pc := 2, acc := 5, halted := true } := by
  sorry

/-- The executable interpreter only visits reachable states. -/
theorem run_reachable (program : List Op) (steps : Nat) (config : Config)
    (hReach : Reachable program config) :
    Reachable program (run program steps config) := by
  sorry

/-- Multi-step reachability from an arbitrary start state, not only `init`. -/
inductive Steps (program : List Op) : Config → Config → Prop where
  | refl {config : Config} : Steps program config config
  | tail {config mid : Config} :
      Steps program config mid → Steps program config (step program mid)

/--
Once the halt flag is set, every later state on that trace is still halted.
This is safety along a trace, not just safety of one step.
-/
theorem halt_sticky (program : List Op) (start finish : Config)
    (hHalt : start.halted = true) (trace : Steps program start finish) :
    finish.halted = true := by
  sorry

/-- Scheduler state: the core, plus a clock the timer interrupt can advance. -/
structure SysState where
  cfg : Config
  time : Nat
  deriving DecidableEq, Repr

/--
Nondeterministic step. `exec` retires one instruction; `tick` only advances time.
Both are always enabled — the scheduler, not the core, chooses.
-/
inductive SysStep (program : List Op) : SysState → SysState → Prop where
  | exec {state : SysState} : SysStep program state { state with cfg := step program state.cfg }
  | tick {state : SysState} : SysStep program state { state with time := state.time + 1 }

/-- Every interleaving of executes and ticks, from a zeroed clock. -/
inductive SysReachable (program : List Op) : SysState → Prop where
  | init : SysReachable program { cfg := init, time := 0 }
  | step {state state' : SysState} :
      SysReachable program state → SysStep program state state' → SysReachable program state'

#guard decide (
  ({ cfg := step sampleProgram init, time := 0 } : SysState) ≠ { cfg := init, time := 1 })

/--
Socratic prompt (counterexample). Which field separates the `exec` and `tick` successors of the boot state, even when `step` is a no-op?
-/
theorem scheduler_not_deterministic (program : List Op) :
    ∃ state next₁ next₂,
      SysStep program state next₁ ∧ SysStep program state next₂ ∧ next₁ ≠ next₂ := by
  sorry

/--
Ticks do not invent core states. The configuration embedded in any schedule
is reachable in the deterministic machine.
-/
theorem scheduler_cfg_reachable (program : List Op) (state : SysState)
    (hReach : SysReachable program state) : Reachable program state.cfg := by
  sorry

/-- Program-counter safety survives every schedule, because it survived every core trace. -/
theorem scheduler_pc_bounded (program : List Op) (state : SysState)
    (hReach : SysReachable program state) : state.cfg.pc ≤ program.length := by
  sorry

end Week04.Lesson01
