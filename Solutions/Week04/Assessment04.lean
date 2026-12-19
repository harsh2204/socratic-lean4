import Std.Tactic.BVDecide

/-!
# Week 4 assessment — seal the boot checksum

The boot firmware charges a device by incrementing `sum` once per loop index,
then seals the result. Two safety claims are true of every reachable state
and neither one is inductive on its own:

* `sum ≤ sealLimit` (the charge never passes the budget)
* `sealed = true → sum = sealLimit` (a seal commits exactly the budget)

One strengthened invariant implies both. The sealed checksum is then packed
into a 16-bit MMIO word; `bv_decide` checks the packing and that a charge this
small cannot wrap an 8-bit adder.

`bv_decide` may depend on `propext`, `Classical.choice`, `Quot.sound`, and a
generated `‹theorem›._native.bv_decide.ax_*` axiom (`Lean.Meta.nativeEqTrue`),
which trusts the compiler on the verified LRAT checker. That is the Lean 4.37
form of `Lean.ofReduceBool` / `Lean.trustCompiler`. These proofs do not use `sorryAx`.
-/

namespace Week04.Assessment04

def sealLimit : Nat := 4

structure Seal where
  index : Nat
  sum : Nat
  sealed : Bool
  deriving DecidableEq, Repr

def sealInit : Seal := { index := 0, sum := 0, sealed := false }

inductive SStep : Seal → Seal → Prop where
  | add {state : Seal} :
      state.sealed = false → state.index < sealLimit →
        SStep state { index := state.index + 1, sum := state.sum + 1, sealed := false }
  | commit {state : Seal} :
      state.sealed = false → state.index = sealLimit →
        SStep state { state with sealed := true }
  | idle {state : Seal} :
      state.sealed = true → SStep state state

inductive SReach : Seal → Prop where
  | init : SReach sealInit
  | step {state state' : Seal} : SReach state → SStep state state' → SReach state'

def SumSafe (state : Seal) : Prop := state.sum ≤ sealLimit

def CommitSafe (state : Seal) : Prop := state.sealed = true → state.sum = sealLimit

/--
Strengthened invariant.
`sum = index` kills the "charge without stepping the index" CTI.
`index ≤ sealLimit` is the inductive bound the `add` guard maintains.
`sealed → index = sealLimit` kills a seal that commits the wrong checksum.
-/
def SealInv (state : Seal) : Prop :=
  state.sum = state.index ∧ state.index ≤ sealLimit ∧ (state.sealed = true → state.index = sealLimit)

def boot (steps : Nat) (state : Seal) : Seal :=
  match steps with
  | 0 => state
  | steps + 1 =>
      let state' :=
        if state.sealed = false ∧ state.index < sealLimit then
          { index := state.index + 1, sum := state.sum + 1, sealed := false }
        else if state.sealed = false ∧ state.index = sealLimit then
          { state with sealed := true }
        else
          state
      boot steps state'

#guard boot 4 sealInit = { index := 4, sum := 4, sealed := false }
#guard boot 5 sealInit = { index := 4, sum := 4, sealed := true }
#guard boot 8 sealInit = { index := 4, sum := 4, sealed := true }

/-- Charge-only CTI: the sum is already at the budget, but `add` is still enabled. -/
def sumCTI : Seal := { index := 0, sum := sealLimit, sealed := false }

/--
Socratic prompt (counterexample). `SumSafe` holds of `sumCTI`.
Which rule fires, and what is `sum` afterwards?
-/
theorem sumSafe_has_cti : ∃ state state', SumSafe state ∧ SStep state state' ∧ ¬ SumSafe state' := by
  refine ⟨sumCTI, { index := 1, sum := sealLimit + 1, sealed := false }, Nat.le_refl _, ?_, ?_⟩
  · exact SStep.add rfl (by decide : sumCTI.index < sealLimit)
  · intro hSafe
    exact Nat.not_succ_le_self sealLimit hSafe

theorem not_sumSafe_inductive : ¬ ∀ state state', SumSafe state → SStep state state' → SumSafe state' := by
  intro hInductive
  obtain ⟨state, state', hSafe, hStep, hBad⟩ := sumSafe_has_cti
  exact hBad (hInductive state state' hSafe hStep)

/-- Commit CTI: the index is ready to seal, but the checksum is still 0. -/
def commitCTI : Seal := { index := sealLimit, sum := 0, sealed := false }

/--
Socratic prompt (counterexample). `CommitSafe` holds of `commitCTI` only because
the flag is still false. Which rule makes the flag true without repairing `sum`?
-/
theorem commitSafe_has_cti :
    ∃ state state', CommitSafe state ∧ SStep state state' ∧ ¬ CommitSafe state' := by
  refine ⟨commitCTI, { commitCTI with sealed := true }, ?_, ?_, ?_⟩
  · intro hSealed
    exact Bool.noConfusion hSealed
  · exact SStep.commit rfl rfl
  · intro hCommit
    exact Nat.noConfusion (hCommit rfl)

theorem not_commitSafe_inductive :
    ¬ ∀ state state', CommitSafe state → SStep state state' → CommitSafe state' := by
  intro hInductive
  obtain ⟨state, state', hSafe, hStep, hBad⟩ := commitSafe_has_cti
  exact hBad (hInductive state state' hSafe hStep)

theorem sealInv_init : SealInv sealInit := by
  exact ⟨rfl, Nat.zero_le _, fun hSealed => Bool.noConfusion hSealed⟩

/--
Socratic prompt (explain-why). On `add`, the new sealed-bit is `false`, so the
third conjunct is an implication whose antecedent is `false = true`.
On `seal`, the rule already gives you `index = sealLimit`.
Which conjunct of the *input* invariant do you rewrite when the sum and the index both grow?
-/
theorem sealInv_step (state state' : Seal) (hInv : SealInv state) (hStep : SStep state state') :
    SealInv state' := by
  cases hStep with
  | add _ hLt =>
      obtain ⟨hSum, _, _⟩ := hInv
      dsimp [SealInv]
      exact ⟨by rw [hSum], Nat.succ_le_of_lt hLt, fun hBad => Bool.noConfusion hBad⟩
  | commit _ hIndex =>
      obtain ⟨hSum, hBound, _⟩ := hInv
      dsimp [SealInv]
      exact ⟨hSum, hBound, fun _ => hIndex⟩
  | idle _ =>
      exact hInv

theorem sealInv_reach (state : Seal) (hReach : SReach state) : SealInv state := by
  induction hReach with
  | init => exact sealInv_init
  | step _ hStep ih => exact sealInv_step _ _ ih hStep

theorem sealInv_sumSafe (state : Seal) (hInv : SealInv state) : SumSafe state := by
  obtain ⟨hSum, hBound, _⟩ := hInv
  unfold SumSafe
  rw [hSum]
  exact hBound

theorem sealInv_commitSafe (state : Seal) (hInv : SealInv state) : CommitSafe state := by
  intro hSealed
  obtain ⟨hSum, _, hCommit⟩ := hInv
  rw [hSum]
  exact hCommit hSealed

theorem sumSafe_reach (state : Seal) (hReach : SReach state) : SumSafe state :=
  sealInv_sumSafe state (sealInv_reach state hReach)

/-- Every reachable sealed state commits exactly `sealLimit`. -/
theorem sealed_checksum (state : Seal) (hReach : SReach state) (hSealed : state.sealed = true) :
    state.sum = sealLimit :=
  sealInv_commitSafe state (sealInv_reach state hReach) hSealed

/- The MMIO word that publishes the checksum: immediate in the high 12, opcode in the low 4. -/

def sealOpcode : BitVec 4 := 0xA

def packSeal (checksum : BitVec 12) : BitVec 16 :=
  BitVec.append checksum sealOpcode

def unpackOpcode (word : BitVec 16) : BitVec 4 := word.extractLsb' 0 4
def unpackChecksum (word : BitVec 16) : BitVec 12 := word.extractLsb' 4 12

#guard unpackOpcode (packSeal 4) = sealOpcode
#guard unpackChecksum (packSeal 4) = 4

theorem packSeal_roundtrip (checksum : BitVec 12) :
    unpackOpcode (packSeal checksum) = sealOpcode ∧
      unpackChecksum (packSeal checksum) = checksum := by
  unfold packSeal unpackOpcode unpackChecksum sealOpcode
  bv_decide

/--
A single charge is a small 8-bit add. Operands ≤ 4 sum to something ≤ 8,
so the wide add matches the narrow add.
-/
theorem charge_fits (base offset : BitVec 8) (hBase : base.ule 4 = true) (hOffset : offset.ule 4 = true) :
    (base.zeroExtend 16 + offset.zeroExtend 16).ule 8 = true := by
  bv_decide

theorem charge_no_wrap (base offset : BitVec 8) (hBase : base.ule 4 = true) (hOffset : offset.ule 4 = true) :
    base.zeroExtend 16 + offset.zeroExtend 16 = (base + offset).zeroExtend 16 := by
  bv_decide

end Week04.Assessment04
