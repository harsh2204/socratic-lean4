import Std.Tactic.BVDecide

/-!
# Week 4, Lesson 4 — Bitvectors and `bv_decide`

The assembler packs a MiniVM instruction into a machine word. This file proves
two facts the assembler depends on:

* encode then decode returns the fields you put in (`BitVec.append` is the layout)
* an 8-bit address add agrees with a 16-bit add when both operands are small

`bv_decide` (Lean 4.37, `import Std.Tactic.BVDecide`) bit-blasts a fixed-width
goal and checks the resulting SAT proof with the verified LRAT checker
`Std.Tactic.BVDecide.Reflect.verifyBVExpr`.

Axiom note. `bv_decide` always reasons classically, so a closed goal depends on
the kernel axioms `propext`, `Classical.choice`, and `Quot.sound`. When the
normalizer alone cannot finish the goal, the tactic compiles the checker's
`Bool` and adds one generated axiom

  `‹theorem›._native.bv_decide.ax_* :
      Std.Tactic.BVDecide.Reflect.verifyBVExpr … = true`

via `Lean.Meta.nativeEqTrue`. That axiom is Lean 4.37's way of trusting the
compiler on a closed `Bool`. It plays the role that `Lean.ofReduceBool` and
`Lean.trustCompiler` played in earlier releases. It is not `sorryAx`.
Unfold definitions before calling `bv_decide`: the tactic does not unfold your
own names, and an opaque function is reported as a spurious counterexample.
-/

namespace Week04.Lesson04

inductive Mnemonic where
  | halt
  | nop
  | addi
  | load
  deriving DecidableEq, Repr

def Mnemonic.toBits : Mnemonic → BitVec 4
  | .halt => 0
  | .nop => 1
  | .addi => 2
  | .load => 3

def Mnemonic.ofBits : BitVec 4 → Option Mnemonic
  | 0 => some .halt
  | 1 => some .nop
  | 2 => some .addi
  | 3 => some .load
  | _ => none

#guard Mnemonic.ofBits 2 = some .addi
#guard Mnemonic.ofBits 15 = none
#guard Mnemonic.toBits .load = 3

/--
Socratic prompt (explain-why). `ofBits` sends every code above 3 to `none`. Why is `ofBits (toBits mnemonic) = some mnemonic` still true for every mnemonic?
-/
theorem mnemonic_roundtrip (mnemonic : Mnemonic) :
    Mnemonic.ofBits (Mnemonic.toBits mnemonic) = some mnemonic := by
  cases mnemonic <;> rfl

/-
16-bit layout, low bits on the right:

  [15:4] immediate (12)   [3:0] opcode (4)

`BitVec.append high low` places `high` in the most significant bits.
-/

def encode16 (opcode : BitVec 4) (immediate : BitVec 12) : BitVec 16 :=
  BitVec.append immediate opcode

def decodeOpcode16 (word : BitVec 16) : BitVec 4 :=
  word.extractLsb' 0 4

def decodeImm16 (word : BitVec 16) : BitVec 12 :=
  word.extractLsb' 4 12

#guard encode16 (2 : BitVec 4) (0xABC : BitVec 12) =
  BitVec.append (0xABC : BitVec 12) (2 : BitVec 4)
#guard decodeOpcode16 (encode16 (2 : BitVec 4) (0xABC : BitVec 12)) = (2 : BitVec 4)
#guard decodeImm16 (encode16 (2 : BitVec 4) (0xABC : BitVec 12)) = (0xABC : BitVec 12)

/--
Socratic prompt (predict). After `unfold`, this goal is only `append`, shifts,
and extracts. What does decode have to do to the immediate so the opcode bits
do not leak into it?
-/
theorem roundtrip16 (opcode : BitVec 4) (immediate : BitVec 12) :
    decodeOpcode16 (encode16 opcode immediate) = opcode ∧
      decodeImm16 (encode16 opcode immediate) = immediate := by
  unfold encode16 decodeOpcode16 decodeImm16
  bv_decide

theorem opcode_masked (opcode : BitVec 4) (immediate : BitVec 12) :
    encode16 opcode immediate &&& (0xF : BitVec 16) = opcode.zeroExtend 16 := by
  unfold encode16
  bv_decide

/-- Changing the opcode does not change the immediate field. -/
theorem immediate_independent (opcode₁ opcode₂ : BitVec 4) (immediate : BitVec 12) :
    decodeImm16 (encode16 opcode₁ immediate) = decodeImm16 (encode16 opcode₂ immediate) := by
  unfold encode16 decodeImm16
  bv_decide

/-
32-bit layout:

  [31:16] imm16  [15:12] rs  [11:8] rd  [7:0] opcode
-/

def encode32 (opcode : BitVec 8) (rd rs : BitVec 4) (immediate : BitVec 16) : BitVec 32 :=
  BitVec.append immediate (BitVec.append rs (BitVec.append rd opcode))

def decodeOpcode32 (word : BitVec 32) : BitVec 8 := word.extractLsb' 0 8
def decodeRd32 (word : BitVec 32) : BitVec 4 := word.extractLsb' 8 4
def decodeRs32 (word : BitVec 32) : BitVec 4 := word.extractLsb' 12 4
def decodeImm32 (word : BitVec 32) : BitVec 16 := word.extractLsb' 16 16

#guard decodeOpcode32 (encode32 (0x12 : BitVec 8) (1 : BitVec 4) (3 : BitVec 4) (0xBEEF : BitVec 16)) =
  (0x12 : BitVec 8)
#guard decodeRd32 (encode32 (0x12 : BitVec 8) (1 : BitVec 4) (3 : BitVec 4) (0xBEEF : BitVec 16)) =
  (1 : BitVec 4)
#guard decodeRs32 (encode32 (0x12 : BitVec 8) (1 : BitVec 4) (3 : BitVec 4) (0xBEEF : BitVec 16)) =
  (3 : BitVec 4)
#guard decodeImm32 (encode32 (0x12 : BitVec 8) (1 : BitVec 4) (3 : BitVec 4) (0xBEEF : BitVec 16)) =
  (0xBEEF : BitVec 16)

theorem roundtrip32 (opcode : BitVec 8) (rd rs : BitVec 4) (immediate : BitVec 16) :
    decodeOpcode32 (encode32 opcode rd rs immediate) = opcode ∧
      decodeRd32 (encode32 opcode rd rs immediate) = rd ∧
      decodeRs32 (encode32 opcode rd rs immediate) = rs ∧
      decodeImm32 (encode32 opcode rd rs immediate) = immediate := by
  unfold encode32 decodeOpcode32 decodeRd32 decodeRs32 decodeImm32
  bv_decide

/-
The 8-bit ALU wraps. 200 + 100 = 300, and 300 - 256 = 44.
The same sum in 16 bits is 300, so zero-extending *after* the 8-bit add
disagrees with adding the zero-extended operands.
-/

#guard ((200 : BitVec 8) + (100 : BitVec 8)) = (44 : BitVec 8)
#guard ((200 : BitVec 8).zeroExtend 16 + (100 : BitVec 8).zeroExtend 16) = (300 : BitVec 16)
#guard ((200 : BitVec 8).zeroExtend 16 + (100 : BitVec 8).zeroExtend 16) !=
  (((200 : BitVec 8) + (100 : BitVec 8)).zeroExtend 16)

/-- The low 8 bits of a wide add are exactly the wrapping 8-bit add. -/
theorem low_bits_match_wrap (x y : BitVec 8) :
    (x.zeroExtend 16 + y.zeroExtend 16).extractLsb' 0 8 = x + y := by
  bv_decide

/--
Socratic prompt (predict). Both operands are at most 100, so their sum is at most 200.
Why is the hypothesis `ule 100` essential, given the concrete wrap above?
`ule` is a `Bool`; `bv_decide` wants the hypothesis in the form `⋯ = true`.
-/
theorem bounded_sum_fits (x y : BitVec 8) (hx : x.ule 100 = true) (hy : y.ule 100 = true) :
    (x.zeroExtend 16 + y.zeroExtend 16).ule 200 = true := by
  bv_decide

/-- Under that bound the 8-bit add does not wrap: it agrees with the 16-bit add. -/
theorem bounded_add_no_wrap (x y : BitVec 8) (hx : x.ule 100 = true) (hy : y.ule 100 = true) :
    x.zeroExtend 16 + y.zeroExtend 16 = (x + y).zeroExtend 16 := by
  bv_decide

/-- XOR is its own inverse, at the word width of the 32-bit encoding. -/
theorem xor_involutive (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by
  bv_decide

end Week04.Lesson04
