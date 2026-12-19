/-
Assessment 03 — A well-formed MiniVM state

Combine the three ideas from this week on one machine image:

* `OpStack` is a `Subtype`: length `≤ 4` is intrinsic.
* `pc` is a `Fin codeSize`: the program counter cannot leave the image.
* `Below` is an inductive invariant on the operand words (each immediate `< 256`).
* `RegFile` / `SymTab` are `Std` maps. Register laws are read-after-write and
  non-interference. Symbol addresses `< codeSize` are *extrinsic*: `insert`
  will accept a bad address, so `bindSym` has to carry the proof.

Socratic prompts:

1. Spot the flaw. `loosePush` only assumes `length ≤ cap`. Give a concrete
   stack where the result is longer than `cap`.
2. Predict. `pushConst` then `popOp` on a non-full stack. Which fields of
   `Image` change along the way, and which equal the original at the end?
3. Explain why. `regWrite` cannot break `addrsInRange`. `bindSym` can.
   What is the difference in the types?
-/

import Std.Data.HashMap
import Std.Data.TreeMap

namespace MiniVM.Assess

abbrev Word := Nat
abbrev Reg := Nat

abbrev opCap : Nat := 4
abbrev codeSize : Nat := 8
abbrev immBound : Nat := 256

abbrev OpStack := { xs : List Word // xs.length ≤ opCap }
abbrev RegFile := Std.HashMap Reg Word
abbrev SymTab := Std.TreeMap String Nat

def tryPush (s : OpStack) (x : Word) : Option OpStack :=
  if h : s.val.length < opCap then
    some ⟨x :: s.val, by simp; omega⟩
  else
    none

def tryPop (s : OpStack) : Option (Word × OpStack) :=
  match hs : s.val with
  | [] => none
  | x :: xs =>
    some (x, ⟨xs, by
      have hlen := s.property
      rw [hs] at hlen
      simp at hlen
      omega⟩)

theorem pop_tryPush (s : OpStack) (x : Word) (h : s.val.length < opCap) :
    (tryPush s x).bind tryPop = some (x, s) := by
  simp [tryPush, tryPop, h]

theorem tryPush_full (s : OpStack) (x : Word) (h : s.val.length = opCap) :
    tryPush s x = none := by
  simp [tryPush, h]

/-- The bug from lesson 1, specialized to the operand stack's capacity. -/
def loosePush (cap : Nat) (xs : List Word) (x : Word) (_h : xs.length ≤ cap) : List Word :=
  x :: xs

theorem loosePush_escapes (cap : Nat) (xs : List Word) (x : Word) (h : xs.length = cap) :
    ¬ (loosePush cap xs x (by omega)).length ≤ cap := by
  simp [loosePush, h]

#guard (loosePush opCap [1, 2, 3, 4] 9 (by decide)).length == 5

/-! ## Inductive invariant: every stacked immediate is in range -/

inductive Below (bound : Nat) : List Word → Prop where
  | nil : Below bound []
  | cons (x : Word) (xs : List Word) (hx : x < bound) (hxs : Below bound xs) :
      Below bound (x :: xs)

theorem push_fits (s : OpStack) (x : Word) (h : s.val.length < opCap) :
    (x :: s.val).length ≤ opCap := by
  simp
  omega

theorem push_below (s : OpStack) (x : Word) (hx : x < immBound) (h : Below immBound s.val) :
    Below immBound (x :: s.val) :=
  Below.cons x s.val hx h

theorem pop_below {x : Word} {xs : List Word} (h : Below immBound (x :: xs)) :
    x < immBound ∧ Below immBound xs := by
  cases h with
  | cons _ _ hx hxs =>
    exact ⟨hx, hxs⟩

/-! ## Program counter -/

def bump (pc : Fin codeSize) : Option (Fin codeSize) :=
  if h : pc.val + 1 < codeSize then
    some ⟨pc.val + 1, h⟩
  else
    none

theorem bump_advance (pc : Fin codeSize) (h : pc.val + 1 < codeSize) :
    bump pc = some ⟨pc.val + 1, h⟩ := by
  simp [bump, h]

theorem bump_halt (pc : Fin codeSize) (h : pc.val + 1 = codeSize) :
    bump pc = none := by
  have hlt : ¬ pc.val + 1 < codeSize := by omega
  simp [bump, hlt]

theorem pc_in_range (pc : Fin codeSize) : pc.val < codeSize :=
  pc.isLt

/-! ## Maps -/

def regRead (rf : RegFile) (r : Reg) : Word :=
  (rf[r]?).getD 0

def regWrite (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  rf.insert r v

def addrsInRange (t : SymTab) : Prop :=
  ∀ (name : String) (addr : Nat), t[name]? = some addr → addr < codeSize

theorem reg_read_after_write (rf : RegFile) (r : Reg) (v : Word) :
    regRead (regWrite rf r v) r = v := by
  simp [regRead, regWrite]

theorem reg_write_preserves_other (rf : RegFile) (r r' : Reg) (v : Word) (h : r ≠ r') :
    regRead (regWrite rf r v) r' = regRead rf r' := by
  simp [regRead, regWrite, Std.HashMap.getElem?_insert, beq_false_of_ne h]

theorem empty_addrs : addrsInRange (∅ : SymTab) := by
  intro _ _ h
  simp at h

theorem bind_preserves_range (t : SymTab) (name : String) (addr : Nat)
    (haddr : addr < codeSize) (h : addrsInRange t) :
    addrsInRange (t.insert name addr) := by
  intro n a ha
  rw [Std.TreeMap.getElem?_insert] at ha
  split at ha
  · cases ha
    exact haddr
  · exact h n a ha

/-! ## The image, and the operations that must preserve it -/

structure Image where
  stack : OpStack
  regs : RegFile
  syms : SymTab
  pc : Fin codeSize

def pushConst (m : Image) (x : Word) : Option Image :=
  match tryPush m.stack x with
  | none => none
  | some s => some { m with stack := s }

def pushReg (m : Image) (r : Reg) : Option Image :=
  match tryPush m.stack (regRead m.regs r) with
  | none => none
  | some s => some { m with stack := s }

def popOp (m : Image) : Option Image :=
  match tryPop m.stack with
  | none => none
  | some (_, s) => some { m with stack := s }

def writeReg (m : Image) (r : Reg) (v : Word) : Image :=
  { m with regs := regWrite m.regs r v }

def bindSym (m : Image) (name : String) (addr : Nat) (addrInRange : addr < codeSize) : Image :=
  if stillInRange : addr < codeSize then
    { m with syms := m.syms.insert name addr }
  else
    absurd addrInRange stillInRange

def step (m : Image) : Option Image :=
  match bump m.pc with
  | none => none
  | some pc => some { m with pc := pc }

theorem pushConst_preserves_regs (m : Image) (x : Word) (h : m.stack.val.length < opCap) :
    (pushConst m x).map (fun m' => m'.regs) = some m.regs := by
  simp [pushConst, tryPush, h]

theorem pushConst_preserves_syms (m : Image) (x : Word) (h : m.stack.val.length < opCap) :
    (pushConst m x).map (fun m' => m'.syms) = some m.syms := by
  simp [pushConst, tryPush, h]

theorem pop_pushConst (m : Image) (x : Word) (h : m.stack.val.length < opCap) :
    (pushConst m x >>= popOp) = some m := by
  simp [pushConst, popOp, tryPush, tryPop, h]

theorem pushReg_top (m : Image) (r : Reg) (h : m.stack.val.length < opCap) :
    (pushReg m r).map (fun m' => m'.stack.val.head?) = some (some (regRead m.regs r)) := by
  simp [pushReg, tryPush, h]

theorem writeReg_read (m : Image) (r : Reg) (v : Word) :
    regRead (writeReg m r v).regs r = v :=
  reg_read_after_write m.regs r v

theorem writeReg_other (m : Image) (r r' : Reg) (v : Word) (h : r ≠ r') :
    regRead (writeReg m r v).regs r' = regRead m.regs r' :=
  reg_write_preserves_other m.regs r r' v h

theorem writeReg_preserves_syms (m : Image) (r : Reg) (v : Word) :
    (writeReg m r v).syms = m.syms :=
  rfl

theorem writeReg_preserves_stack (m : Image) (r : Reg) (v : Word) :
    (writeReg m r v).stack = m.stack :=
  rfl

theorem bind_lookup (m : Image) (name : String) (addr : Nat) (h : addr < codeSize) :
    (bindSym m name addr h).syms[name]? = some addr := by
  simp [bindSym, h]

theorem bind_keeps_range (m : Image) (name : String) (addr : Nat)
    (haddr : addr < codeSize) (h : addrsInRange m.syms) :
    addrsInRange (bindSym m name addr haddr).syms := by
  have hsyms : (bindSym m name addr haddr).syms = m.syms.insert name addr := by
    simp [bindSym, haddr]
  rw [hsyms]
  exact bind_preserves_range m.syms name addr haddr h

theorem step_advances (m : Image) (h : m.pc.val + 1 < codeSize) :
    (step m).map (fun m' => m'.pc.val) = some (m.pc.val + 1) := by
  simp [step, bump, h]

def emptyImage : Image where
  stack := ⟨[], by decide⟩
  regs := ∅
  syms := ∅
  pc := ⟨0, by decide⟩

def runDemo : Option Image := do
  let m1 := writeReg emptyImage 1 42
  let m2 ← pushReg m1 1
  let m3 ← pushConst m2 7
  let m4 := bindSym m3 "main" 0 (by decide)
  popOp m4

#guard (runDemo |>.map (fun m => m.stack.val)) == some [42]
#guard (runDemo |>.map (fun m => regRead m.regs 1)) == some 42
#guard (runDemo |>.map (fun m => m.syms["main"]?)) == some (some 0)
#guard (runDemo |>.map (fun m => m.pc.val)) == some 0
#guard (step ⟨⟨[], by decide⟩, ∅, ∅, ⟨7, by decide⟩⟩).isNone

end MiniVM.Assess
