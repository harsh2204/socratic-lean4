/-!
Quick read — PStep s t means one legal move from s to t. Mutual exclusion means at
most one participant is inside. Which flag should match the owner?

# Week 4, Lesson 3 — Protocol safety

MiniVM's guest and its device driver share one MMIO register, `devReg`.
A lock mediates the critical section:

* `acquire` only from `free`, and only if that agent is not already inside
* `release` only by the recorded holder
* `write` only from inside the critical section

Mutual exclusion — guest and driver are not both inside — is the safety
property. It is true of every reachable state. It is not inductive: a state
can satisfy mutual exclusion, take a legal-looking acquire, and break it.
The inductive invariant is the coupling you already practiced in Lesson 2:
the lock owner *is* whoever is inside, and nobody is inside when the lock is free.

"No unauthorized write" is then a theorem about traces, not an extra guard.
-/

namespace Week04.Lesson03

inductive Agent where
  | guest
  | driver
  deriving DecidableEq, BEq, Repr

inductive Lock where
  | free
  | held (owner : Agent)
  deriving DecidableEq, BEq, Repr

structure PState where
  lock : Lock
  guestCS : Bool
  driverCS : Bool
  devReg : Nat
  deriving DecidableEq, BEq, Repr

def initP : PState where
  lock := .free
  guestCS := false
  driverCS := false
  devReg := 0

def cs (state : PState) : Agent → Bool
  | .guest => state.guestCS
  | .driver => state.driverCS

def doAcquire (agent : Agent) (state : PState) : PState :=
  match agent with
  | .guest => { state with lock := .held .guest, guestCS := true }
  | .driver => { state with lock := .held .driver, driverCS := true }

def doRelease (agent : Agent) (state : PState) : PState :=
  match agent with
  | .guest => { state with lock := .free, guestCS := false }
  | .driver => { state with lock := .free, driverCS := false }

def doWrite (state : PState) (value : Nat) : PState :=
  { state with devReg := value }

inductive PStep : PState → PState → Prop where
  | acquire {state : PState} (agent : Agent) :
      state.lock = .free → cs state agent = false → PStep state (doAcquire agent state)
  | release {state : PState} (agent : Agent) :
      state.lock = .held agent → cs state agent = true → PStep state (doRelease agent state)
  | write {state : PState} (agent : Agent) (value : Nat) :
      cs state agent = true → PStep state (doWrite state value)

inductive PReach : PState → Prop where
  | init : PReach initP
  | step {state state' : PState} : PReach state → PStep state state' → PReach state'

/-- Lock owner and critical-section flags agree. This is the strengthened invariant. -/
def LockInv (state : PState) : Prop :=
  match state.lock with
  | .free => state.guestCS = false ∧ state.driverCS = false
  | .held .guest => state.guestCS = true ∧ state.driverCS = false
  | .held .driver => state.guestCS = false ∧ state.driverCS = true

/-- Bare mutual exclusion. True on reachable states; not inductive by itself. -/
def Mutex (state : PState) : Prop :=
  ¬ (state.guestCS = true ∧ state.driverCS = true)

inductive Action where
  | acquire (agent : Agent)
  | release (agent : Agent)
  | write (agent : Agent) (value : Nat)
  deriving DecidableEq, Repr

/-- Executable scheduler. `none` means the action was refused. -/
def apply (state : PState) : Action → Option PState
  | .acquire agent =>
      if state.lock == .free && !(cs state agent) then some (doAcquire agent state) else none
  | .release agent =>
      if state.lock == .held agent && cs state agent then some (doRelease agent state) else none
  | .write agent value =>
      if cs state agent then some (doWrite state value) else none

def runTrace (state : PState) : List Action → Option PState
  | [] => some state
  | action :: rest =>
      match apply state action with
      | none => none
      | some state' => runTrace state' rest

def mutexB (state : PState) : Bool := !(state.guestCS && state.driverCS)

#guard apply initP (.acquire .guest) =
  some { lock := .held .guest, guestCS := true, driverCS := false, devReg := 0 }
#guard apply initP (.write .guest 5) = none
#guard (apply initP (.acquire .guest) >>= fun state => apply state (.acquire .driver)) = none
#guard runTrace initP [.acquire .guest, .write .guest 4, .release .guest, .acquire .driver] =
  some { lock := .held .driver, guestCS := false, driverCS := true, devReg := 4 }
#guard runTrace initP [.acquire .guest, .acquire .driver] = none
#guard match runTrace initP [.acquire .driver, .write .driver 9, .release .driver] with
  | some state => mutexB state && state.devReg == 9 && state.lock == .free
  | none => false

theorem lockInv_init : LockInv initP := by
  sorry

theorem lockInv_free (state : PState) (hInv : LockInv state) (hFree : state.lock = .free) :
    state.guestCS = false ∧ state.driverCS = false := by
  sorry

theorem lockInv_guest (state : PState) (hInv : LockInv state) (hHeld : state.lock = .held .guest) :
    state.guestCS = true ∧ state.driverCS = false := by
  sorry

theorem lockInv_driver (state : PState) (hInv : LockInv state) (hHeld : state.lock = .held .driver) :
    state.guestCS = false ∧ state.driverCS = true := by
  sorry

/--
Socratic prompt (explain-why). Acquire is allowed only when the lock is free.
If `LockInv` holds, both flags are already false — so acquire turns on exactly
one flag. Which hypothesis are you using for the flag acquire does *not* write?
-/
theorem lockInv_step (state state' : PState) (hInv : LockInv state) (hStep : PStep state state') :
    LockInv state' := by
  sorry

theorem lockInv_reach (state : PState) (hReach : PReach state) : LockInv state := by
  sorry

theorem mutex_of_lockInv (state : PState) (hInv : LockInv state) : Mutex state := by
  sorry

theorem mutex_reach (state : PState) (hReach : PReach state) : Mutex state := by
  sorry

/--
The unreachable state Lesson 2 taught you to look for.
The driver flag is set while the lock is free, so a guest acquire turns both flags on.
-/
def mutexCTI : PState where
  lock := .free
  guestCS := false
  driverCS := true
  devReg := 0

/--
Socratic prompt (counterexample). `Mutex` holds of `mutexCTI`. Which single rule breaks it?
-/
theorem mutex_has_cti : ∃ state state', Mutex state ∧ PStep state state' ∧ ¬ Mutex state' := by
  sorry

theorem not_mutex_inductive :
    ¬ ∀ state state', Mutex state → PStep state state' → Mutex state' := by
  sorry

/-- Being inside the critical section means you are the recorded holder. -/
theorem cs_implies_holder (state : PState) (agent : Agent) (hInv : LockInv state)
    (hIn : cs state agent = true) : state.lock = .held agent := by
  sorry

/--
Socratic prompt (spot-the-flaw). "The write rule already checks `cs`, so an
inductive invariant is unnecessary." The rule stops a write from *this* state
when the flag is false. It does not, by itself, tell you that a flag which is
true belongs to the lock holder. Close that gap for any reachable state whose
register actually changes.
-/
theorem devReg_change_by_holder (state state' : PState) (hReach : PReach state)
    (hStep : PStep state state') (hChanged : state'.devReg ≠ state.devReg) :
    ∃ agent, state.lock = .held agent ∧ cs state agent = true := by
  sorry

end Week04.Lesson03
