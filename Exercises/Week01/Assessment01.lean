/-!
Quick read — Before choosing a tactic, read ¬ (∀ …) as “the promise fails
somewhere”. Which input would expose the bug?

@exercise assessment01
@title Week 1 Assessment
@week 1
@subskill w1.integrate

Week 1 · Assessment — no new tactics

Use only what the four lessons introduced: definitions by pattern
matching, `rfl`, `exact`, `intro`, `rw`, `calc`, `cases`, and a
counterexample inhabiting a negation.

The scaffolding (`xor`, `toggle`, `penalty`, `eval`) is given and
guarded. The stubs are the assessment. Hints are shorter on purpose;
they are still in `Exercises/Week01/Hints.md` under `assessment01`.
-/

set_option autoImplicit false

namespace Exercises.Week01.Assessment01

-- exercise: applyTwice
def applyTwice {α : Type} (f : α → α) (a : α) : α :=
  sorry

-- #guard applyTwice (fun n => n + 1) 0 == 2
-- #guard applyTwice not true == true

def xor (a b : Bool) : Bool :=
  (a || b) && ! (a && b)

#guard xor true false == true
#guard xor false true == true
#guard xor true true == false
#guard xor false false == false

-- exercise: xor_exclusive
theorem xor_exclusive (b : Bool) : xor b (!b) = true := by
  sorry

-- exercise: not_true_and_false
theorem not_true_and_false : ¬ (True ∧ False) := by
  sorry

inductive Door where
  | closed
  | open
  deriving Repr, BEq, DecidableEq

def toggle : Door → Door
  | .closed => .open
  | .open => .closed

#guard toggle .closed == .open
#guard toggle (toggle .open) == .open

-- exercise: toggle_toggle
theorem toggle_toggle (d : Door) : toggle (toggle d) = d := by
  sorry

-- exercise: toggle_not_id
theorem toggle_not_id : ¬ (∀ d, toggle d = d) := by
  sorry

/-- Late work loses one point, except that a zero stays zero. -/
def penalty (late : Bool) (grade : Nat) : Nat :=
  match late with
  | false => grade
  | true => grade - 1

#guard penalty false 5 == 5
#guard penalty true 5 == 4
#guard penalty true 0 == 0

-- exercise: late_penalty_not_strict
theorem late_penalty_not_strict :
    ¬ (∀ g, penalty true g + 1 = g) := by
  sorry

-- exercise: penalty_after_add_zero
theorem penalty_after_add_zero (g : Nat) : penalty false (g + 0) = g := by
  sorry

inductive Expr where
  | num : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving Repr, BEq, DecidableEq

def eval : Expr → Nat
  | .num n => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

#guard eval (.add (.num 1) (.num 1)) == 2
#guard eval (.mul (.num 1) (.num 1)) == 1

-- exercise: add_is_not_mul
/-- A proposed compiler pass: replace `add` by `mul`. Reject it. -/
theorem add_is_not_mul :
    ¬ (∀ a b, eval (.add (.num a) (.num b)) = eval (.mul (.num a) (.num b))) := by
  sorry

end Exercises.Week01.Assessment01
