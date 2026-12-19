/-!
Week 1 · Lesson 4 — A spec can be wrong
Solution key.
-/

set_option autoImplicit false

namespace Solutions.Week01.Lesson04

inductive Expr where
  | num : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving Repr, BEq, DecidableEq

def eval : Expr → Nat
  | .num n => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

#guard eval (.add (.num 2) (.num 3)) == 5
#guard eval (.mul (.num 4) (.num 0)) == 0
#guard eval (.mul (.num 1) (.num 1)) == 1

def addZero (e : Expr) : Expr :=
  .add e (.num 0)

#guard eval (addZero (.num 7)) == 7

inductive Cmd where
  | inc
  | dec
  | reset
  deriving Repr, BEq, DecidableEq

def step (n : Nat) : Cmd → Nat
  | .inc => n + 1
  | .dec => n - 1
  | .reset => 0

#guard step 0 .dec == 0
#guard step 3 .dec == 2
#guard step (step 0 .dec) .inc == 1
#guard step (step 4 .inc) .dec == 4

theorem addZero_sound (e : Expr) : eval (addZero e) = eval e := by
  calc
    eval (addZero e) = eval e + eval (.num 0) := by rfl
    _ = eval e + 0 := by rfl
    _ = eval e := by rw [Nat.add_zero]

theorem mulOne_not_addSelf :
    ¬ (∀ e, eval (.mul e (.num 1)) = eval (.add e e)) := by
  intro claim
  have counterexample := claim (.num 1)
  cases counterexample

theorem dec_inc_not_id :
    ¬ (∀ n, step (step n .dec) .inc = n) := by
  intro claim
  have counterexample := claim 0
  cases counterexample

theorem inc_dec_id (n : Nat) : step (step n .inc) .dec = n := by
  rfl

end Solutions.Week01.Lesson04
