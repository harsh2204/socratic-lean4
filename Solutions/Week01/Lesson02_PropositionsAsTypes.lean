/-!
Week 1 · Lesson 2 — Proofs are programs
Solution key.
-/

set_option autoImplicit false

namespace Solutions.Week01.Lesson02

#guard (2 + 2 == 4) == true
#guard (!false) == true

set_option linter.defProp false in
def andIntro (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  And.intro hp hq

#check andIntro

theorem eqRefl (n : Nat) : n = n := by
  rfl

theorem exactDemo (p : Prop) (hp : p) : p := by
  exact hp

theorem modusPonens (p q : Prop) (hpq : p → q) (hp : p) : q := by
  exact hpq hp

theorem andSwap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  exact And.intro (And.right h) (And.left h)

theorem curry (p q r : Prop) (h : p ∧ q → r) (hp : p) (hq : q) : r := by
  exact h (And.intro hp hq)

theorem uncurry (p q r : Prop) (h : p → q → r) (hpq : p ∧ q) : r := by
  exact h (And.left hpq) (And.right hpq)

theorem falseElim (p : Prop) (h : False) : p := by
  exact False.elim h

theorem notFalse : ¬False := by
  intro h
  exact h

theorem fstOfAnd (p q : Prop) (h : p ∧ q) : p := by
  exact And.left h

end Solutions.Week01.Lesson02
