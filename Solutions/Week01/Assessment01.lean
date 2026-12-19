/-!
Week 1 · Assessment
Solution key.
-/

set_option autoImplicit false

namespace Solutions.Week01.Assessment01

def applyTwice {α : Type} (f : α → α) (a : α) : α :=
  f (f a)

#guard applyTwice (fun n => n + 1) 0 == 2
#guard applyTwice not true == true

def xor (a b : Bool) : Bool :=
  (a || b) && ! (a && b)

#guard xor true false == true
#guard xor false true == true
#guard xor true true == false
#guard xor false false == false

theorem xor_exclusive (b : Bool) : xor b (!b) = true := by
  cases b <;> rfl

theorem not_true_and_false : ¬ (True ∧ False) := by
  intro h
  exact And.right h

inductive Door where
  | closed
  | open
  deriving Repr, BEq, DecidableEq

def toggle : Door → Door
  | .closed => .open
  | .open => .closed

#guard toggle .closed == .open
#guard toggle (toggle .open) == .open

theorem toggle_toggle (d : Door) : toggle (toggle d) = d := by
  cases d <;> rfl

theorem toggle_not_id : ¬ (∀ d, toggle d = d) := by
  intro claim
  have counterexample := claim .closed
  cases counterexample

def penalty (late : Bool) (grade : Nat) : Nat :=
  match late with
  | false => grade
  | true => grade - 1

#guard penalty false 5 == 5
#guard penalty true 5 == 4
#guard penalty true 0 == 0

theorem late_penalty_not_strict :
    ¬ (∀ g, penalty true g + 1 = g) := by
  intro claim
  have counterexample := claim 0
  cases counterexample

theorem penalty_after_add_zero (g : Nat) : penalty false (g + 0) = g := by
  calc
    penalty false (g + 0) = g + 0 := by rfl
    _ = g := by rw [Nat.add_zero]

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

theorem add_is_not_mul :
    ¬ (∀ a b, eval (.add (.num a) (.num b)) = eval (.mul (.num a) (.num b))) := by
  intro claim
  have counterexample := claim 1 1
  cases counterexample

end Solutions.Week01.Assessment01
