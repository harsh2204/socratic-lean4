/-
Quick read — A dependent type can mention a value. Fin n stores an index below n.
In { x // P x }, ⟨x, h⟩ packages the data with evidence that it follows the rule.

EXERCISE. Prove every `sorry`. Leave the definitions and the `#guard` tests alone.
This file imports only the Lean prelude and `Std`, so it also runs unchanged at
https://live.lean-lang.org .

Lesson 01 — Intrinsic vs. extrinsic invariants
MiniVM's operand stack is not allowed to grow past its capacity.

Two ways to say that:

* Extrinsic. The stack is an ordinary `List`. The bound is a separate theorem
  you must prove (and can forget to prove).
* Intrinsic. The bound lives in the type — a `Subtype` (`{ xs // xs.length ≤ cap }`)
  or a `Fin n` index — so an illegal value cannot be built at all.

Socratic prompts (answer before you read the proofs):

1. Predict. `loosePush` typechecks with hypothesis `s.length ≤ cap`, then returns
   `x :: s`. Can the result have length `cap + 1`?
2. Spot the flaw. Which mistakes does `Fin n` reject that a bare `Nat` index
   plus a later theorem can only catch after the fact?
3. Explain why. `Fin n` and `{ k : Nat // k < n }` are not the same type.
   What do the two conversion theorems actually buy you?
-/

namespace MiniVM.Stack

abbrev Word := Nat

/-! ## Extrinsic: a list, and a proof you can drop -/

abbrev EStack := List Word

/-- Push, with the capacity proof kept *outside* the data. -/
def ePush (s : EStack) (x : Word) : EStack :=
  x :: s

def ePop : EStack → Option (Word × EStack)
  | [] => none
  | x :: xs => some (x, xs)

/-- The honest obligation: there is room for one more cell. -/
theorem ePush_within (cap : Nat) (s : EStack) (x : Word) (h : s.length < cap) :
    (ePush s x).length ≤ cap := by
  sorry

theorem ePop_ePush (s : EStack) (x : Word) :
    ePop (ePush s x) = some (x, s) := by
  sorry

/--
A broken checker. `≤ cap` is true of a stack that is already full, and `cons`
then steps past the capacity. The type of `loosePush` does not stop this.
-/
def loosePush (cap : Nat) (s : EStack) (x : Word) (_h : s.length ≤ cap) : EStack :=
  x :: s

theorem loosePush_escapes (cap : Nat) (s : EStack) (x : Word) (h : s.length = cap) :
    ¬ (loosePush cap s x (by omega)).length ≤ cap := by
  sorry

#guard ePop (ePush [1, 2] 9) == some (9, [1, 2])
#guard (loosePush 2 [0, 0] 7 (by decide)).length == 3

/-! ## Intrinsic: the bound is part of the value -/

abbrev IStack (cap : Nat) := { xs : List Word // xs.length ≤ cap }

def tryPush {cap : Nat} (s : IStack cap) (x : Word) : Option (IStack cap) :=
  if h : s.val.length < cap then
    some ⟨x :: s.val, by simp; omega⟩
  else
    none

def tryPop {cap : Nat} (s : IStack cap) : Option (Word × IStack cap) :=
  match hs : s.val with
  | [] => none
  | x :: xs =>
    some (x, ⟨xs, by
      have hlen := s.property
      rw [hs] at hlen
      simp at hlen
      omega⟩)

theorem tryPush_full {cap : Nat} (s : IStack cap) (x : Word) (h : s.val.length = cap) :
    tryPush s x = none := by
  sorry

theorem pop_tryPush {cap : Nat} (s : IStack cap) (x : Word) (h : s.val.length < cap) :
    (tryPush s x).bind tryPop = some (x, s) := by
  sorry

def s0 : IStack 2 := ⟨[], by decide⟩

#guard (tryPush s0 10 |>.map Subtype.val) == some [10]
#guard (tryPush (⟨[20, 10], by decide⟩ : IStack 2) 30).isNone

/-! ## `Fin n` and `Subtype` are the same idea, two packages -/

abbrev PC (n : Nat) := Fin n

abbrev InRange (n : Nat) := { k : Nat // k < n }

def step {n : Nat} (pc : PC n) : Option (PC n) :=
  if h : pc.val + 1 < n then
    some ⟨pc.val + 1, h⟩
  else
    none

theorem step_advance {n : Nat} (pc : PC n) (h : pc.val + 1 < n) :
    step pc = some ⟨pc.val + 1, h⟩ := by
  sorry

theorem step_halt {n : Nat} (pc : PC n) (h : pc.val + 1 = n) :
    step pc = none := by
  sorry

def toInRange {n : Nat} (i : PC n) : InRange n :=
  ⟨i.val, i.isLt⟩

def ofInRange {n : Nat} (i : InRange n) : PC n :=
  ⟨i.val, i.property⟩

theorem of_to {n : Nat} (i : PC n) : ofInRange (toInRange i) = i := by
  sorry

theorem to_of {n : Nat} (i : InRange n) : toInRange (ofInRange i) = i := by
  sorry

#guard (step (⟨0, by decide⟩ : PC 4) |>.map Fin.val) == some 1
#guard (step (⟨3, by decide⟩ : PC 4)).isNone
#guard (ofInRange (toInRange (⟨2, by decide⟩ : PC 4))).val == 2

end MiniVM.Stack
