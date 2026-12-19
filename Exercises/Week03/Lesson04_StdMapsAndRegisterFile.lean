/-
Quick read — m[k]? returns some value or none. getD supplies a default. Compare
reading the written key with reading a different one.

EXERCISE. Prove every `sorry`. Leave the definitions and the `#guard` tests alone.
This file imports only the Lean prelude and `Std`, so it also runs unchanged at
https://live.lean-lang.org .

Lesson 04 — `Std.HashMap`, `Std.TreeMap`, and MiniVM's tables

The register file is a `Std.HashMap Nat Nat`: sparse, updated on every write.
The symbol table is a `Std.TreeMap String Nat`: ordered by `compare`, so a
dump of entry points is deterministic.

Both maps obey the same two laws:

* Read after write. Looking up the key you just wrote returns that value.
* Non-interference. Writing `k` does not change the value at a different key.

Unmapped registers read as `0`, MiniVM's reset value. Symbol lookup stays an
`Option`, because a missing name is a static error, not a zero address.

Socratic prompts:

1. Predict. Start from `∅`. `regWrite 0 1`, then `regWrite 0 5`. What does
   `regRead 0` return? What does `regRead 1` return?
2. Explain why. `HashMap.getElem?_insert` branches on `k == a`.
   `TreeMap.getElem?_insert` branches on `compare k a = .eq`.
   Why are those the same fact for `Nat` and for `String`?
3. Devil's advocate. "If the register file is a map, I don't need a capacity."
   What did Week 3's `Fin` stack give you that this map does not?
-/

import Std.Data.HashMap
import Std.Data.TreeMap

namespace MiniVM.Tables

abbrev Reg := Nat
abbrev Word := Nat

abbrev RegFile := Std.HashMap Reg Word
abbrev SymTab := Std.TreeMap String Nat

def regRead (rf : RegFile) (r : Reg) : Word :=
  (rf[r]?).getD 0

def regWrite (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  rf.insert r v

def symLookup (t : SymTab) (name : String) : Option Nat :=
  t[name]?

def symBind (t : SymTab) (name : String) (addr : Nat) : SymTab :=
  t.insert name addr

theorem read_empty (r : Reg) : regRead (∅ : RegFile) r = 0 := by
  sorry

theorem reg_read_after_write (rf : RegFile) (r : Reg) (v : Word) :
    regRead (regWrite rf r v) r = v := by
  sorry

theorem reg_overwrite (rf : RegFile) (r : Reg) (v v' : Word) :
    regRead (regWrite (regWrite rf r v) r v') r = v' := by
  sorry

theorem reg_write_preserves_other (rf : RegFile) (r r' : Reg) (v : Word) (h : r ≠ r') :
    regRead (regWrite rf r v) r' = regRead rf r' := by
  sorry

theorem sym_read_after_write (t : SymTab) (name : String) (addr : Nat) :
    symLookup (symBind t name addr) name = some addr := by
  sorry

theorem sym_write_preserves_other (t : SymTab) (a b : String) (addr : Nat) (h : a ≠ b) :
    symLookup (symBind t a addr) b = symLookup t b := by
  sorry

structure VM where
  regs : RegFile
  syms : SymTab

def writeReg (st : VM) (r : Reg) (v : Word) : VM :=
  { st with regs := regWrite st.regs r v }

def bindSym (st : VM) (name : String) (addr : Nat) : VM :=
  { st with syms := symBind st.syms name addr }

theorem writeReg_preserves_syms (st : VM) (r : Reg) (v : Word) :
    (writeReg st r v).syms = st.syms := by
  sorry

theorem bindSym_preserves_regs (st : VM) (name : String) (addr : Nat) :
    (bindSym st name addr).regs = st.regs := by
  sorry

theorem writeReg_read (st : VM) (r : Reg) (v : Word) :
    regRead (writeReg st r v).regs r = v := by
  sorry

theorem writeReg_other (st : VM) (r r' : Reg) (v : Word) (h : r ≠ r') :
    regRead (writeReg st r v).regs r' = regRead st.regs r' := by
  sorry

def demoRegs : RegFile :=
  regWrite (regWrite (∅ : RegFile) 0 42) 1 7

def demoSyms : SymTab :=
  symBind (symBind (∅ : SymTab) "main" 0) "halt" 4

#guard regRead demoRegs 0 == 42
#guard regRead demoRegs 1 == 7
#guard regRead demoRegs 2 == 0
#guard regRead (regWrite demoRegs 0 9) 0 == 9
#guard regRead (regWrite demoRegs 0 9) 1 == 7
#guard symLookup demoSyms "main" == some 0
#guard symLookup (symBind demoSyms "main" 8) "halt" == some 4
#guard symLookup demoSyms "missing" == none

end MiniVM.Tables
