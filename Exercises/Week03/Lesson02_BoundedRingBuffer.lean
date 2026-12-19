/-
Quick read — % gives the remainder. A wrapped index names a slot, while the count
tells you how many slots are live. Which one can equal the capacity?

EXERCISE. Prove every `sorry`. Leave the definitions and the `#guard` tests alone.
This file imports only the Lean prelude and `Std`, so it also runs unchanged at
https://live.lean-lang.org .

Lesson 02 — A bounded ring stack
MiniVM's operand stack has a fixed capacity. We store it in a ring: `cell` is
the slot array (a function out of `Fin n`), `top` is the next free index, and
`count` is how many cells are live. The wrap functions use remainder to cycle
`top`. The type of `count` prevents it from exceeding `n`.

Push writes at `top` and advances it modulo `n`. Pop retreats `top` and reads
that slot. Dead slots may still hold an old word; the abstract stack is the
live window, not the whole array.

Socratic prompts:

1. Predict. Capacity 3, `top = 2`. What is `top` after one more push?
2. Predict. Push `x` on a non-full stack, then pop. Which of `top`, `count`,
   and `cell` come back equal to the old stack?
3. Explain why. Why is `count : Fin (n + 1)` the right type, rather than `Fin n`?
-/

namespace MiniVM.Ring

def wrapSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

def wrapPred {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Stepping forward and back lands on the same slot. Case split: did `+ 1` wrap? -/
theorem wrapPred_wrapSucc {n : Nat} (i : Fin n) : wrapPred (wrapSucc i) = i := by
  sorry

theorem wrapSucc_wrapPred {n : Nat} (i : Fin n) : wrapSucc (wrapPred i) = i := by
  sorry

#guard (wrapSucc (⟨2, by decide⟩ : Fin 3)).val == 0
#guard (wrapPred (⟨0, by decide⟩ : Fin 3)).val == 2
#guard (wrapPred (wrapSucc (⟨2, by decide⟩ : Fin 5))).val == 2

/--
`count.val < n + 1`, so `count.val ≤ n` is not an extra assumption.
`grind` discharges that arithmetic from `Fin.isLt`.
-/
structure RingStack (n : Nat) where
  cell : Fin n → Nat
  top : Fin n
  count : Fin (n + 1)

theorem count_le {n : Nat} (s : RingStack n) : s.count.val ≤ n := by
  sorry

def RingStack.empty (n : Nat) (hn : 0 < n) : RingStack n where
  cell := fun _ => 0
  top := ⟨0, hn⟩
  count := ⟨0, Nat.succ_pos n⟩

def push {n : Nat} (s : RingStack n) (x : Nat) (h : s.count.val < n) : RingStack n where
  cell := fun i => if i = s.top then x else s.cell i
  top := wrapSucc s.top
  count := ⟨s.count.val + 1, by omega⟩

theorem push_count_val {n : Nat} (s : RingStack n) (x : Nat) (h : s.count.val < n) :
    (push s x h).count.val = s.count.val + 1 := by
  sorry

theorem push_count_pos {n : Nat} (s : RingStack n) (x : Nat) (h : s.count.val < n) :
    0 < (push s x h).count.val := by
  sorry

/-- A full stack has no room. The strict inequality push demands is impossible. -/
theorem not_push_when_full {n : Nat} (s : RingStack n) (h : s.count.val = n) :
    ¬ s.count.val < n := by
  sorry

def pop {n : Nat} (s : RingStack n) (h : 0 < s.count.val) : Nat × RingStack n :=
  let top' := wrapPred s.top
  (s.cell top', { s with top := top', count := ⟨s.count.val - 1, by omega⟩ })

/--
Push/pop round-trip. The value comes back, and so do `top` and `count`.
`cell` agrees everywhere except the slot we wrote and then abandoned:
that slot is not in the live window, because we only pushed when `count < n`.
-/
theorem pop_push {n : Nat} (s : RingStack n) (x : Nat) (h : s.count.val < n) :
    (pop (push s x h) (push_count_pos s x h)).fst = x ∧
      (pop (push s x h) (push_count_pos s x h)).snd.top = s.top ∧
      (pop (push s x h) (push_count_pos s x h)).snd.count.val = s.count.val ∧
      (∀ i, i ≠ s.top →
        (pop (push s x h) (push_count_pos s x h)).snd.cell i = s.cell i) := by
  sorry

def push? {n : Nat} (s : RingStack n) (x : Nat) : Option (RingStack n) :=
  if h : s.count.val < n then some (push s x h) else none

def pop? {n : Nat} (s : RingStack n) : Option (Nat × RingStack n) :=
  if h : 0 < s.count.val then some (pop s h) else none

def demo : RingStack 3 :=
  RingStack.empty 3 (by omega)

def pushD (s : RingStack 3) (x : Nat) : RingStack 3 :=
  (push? s x).getD s

#guard ((pop? (push? demo 10 |>.getD demo)).map Prod.fst) == some 10
#guard ((pop? (push? demo 10 |>.getD demo)).map (fun r => r.2.count.val)) == some 0
#guard (pushD (pushD (pushD demo 1) 2) 3).top.val == 0
#guard (pushD (pushD (pushD demo 1) 2) 3).count.val == 3
#guard (push? (pushD (pushD (pushD demo 1) 2) 3) 4).isNone
#guard ((pop? (pushD (pushD (pushD demo 1) 2) 3)).map Prod.fst) == some 3

end MiniVM.Ring
