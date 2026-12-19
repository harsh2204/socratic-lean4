import Init

/-!
# Week 2 · Lesson 04 — Constant-folding soundness

MiniVM expressions are a tree. `eval` gives a tree its meaning in an environment.
`constFold` rebuilds the tree, collapsing `val m + val n` and `val m * val n`.
Soundness is one sentence: folding does not change the value.

A wildcard equation on `Expr` is compiled with a classical split.
Every constructor is written out so the proofs stay free of `Classical.choice`.

`constFold` does not delete `e + 0`. The algebraic law is still true.
Soundness is preservation of meaning, not "every true rewrite is implemented".

`dropLeftLiteral` throws away a left literal even when it is not zero.
`val 0` is not a counterexample. Find a literal that is.
-/

namespace MiniVM

inductive Expr where
  | val : Nat → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving DecidableEq, Repr

abbrev Env := Nat → Nat

def eval (env : Env) : Expr → Nat
  | .val n => n
  | .var index => env index
  | .add left right => eval env left + eval env right
  | .mul left right => eval env left * eval env right

def foldAdd (left right : Expr) : Expr :=
  match left with
  | .val leftValue =>
    match right with
    | .val rightValue => .val (leftValue + rightValue)
    | .var _ => .add left right
    | .add _ _ => .add left right
    | .mul _ _ => .add left right
  | .var _ => .add left right
  | .add _ _ => .add left right
  | .mul _ _ => .add left right

def foldMul (left right : Expr) : Expr :=
  match left with
  | .val leftValue =>
    match right with
    | .val rightValue => .val (leftValue * rightValue)
    | .var _ => .mul left right
    | .add _ _ => .mul left right
    | .mul _ _ => .mul left right
  | .var _ => .mul left right
  | .add _ _ => .mul left right
  | .mul _ _ => .mul left right

def constFold : Expr → Expr
  | .val n => .val n
  | .var index => .var index
  | .add left right => foldAdd (constFold left) (constFold right)
  | .mul left right => foldMul (constFold left) (constFold right)

/-- Drops a left literal even when the literal is not zero. -/
def dropLeftLiteral (left right : Expr) : Expr :=
  match left with
  | .val _ => right
  | .var index => foldAdd (.var index) right
  | .add leftChild rightChild => foldAdd (.add leftChild rightChild) right
  | .mul leftChild rightChild => foldAdd (.mul leftChild rightChild) right

def sevenEnv : Env := fun _ => 7

#guard constFold (.add (.val 2) (.val 3)) = .val 5
#guard constFold (.add (.val 2) (.var 0)) = .add (.val 2) (.var 0)
#guard constFold (.add (.var 0) (.val 0)) = .add (.var 0) (.val 0)
#guard constFold (.add (.add (.val 1) (.val 2)) (.mul (.val 3) (.val 4))) = .val 15
#guard eval sevenEnv (.add (.var 0) (.val 1)) = 8
#guard eval sevenEnv (dropLeftLiteral (.val 1) (.var 0)) = 7
#guard eval sevenEnv (.add (.val 1) (.var 0)) = 8
#guard eval sevenEnv (dropLeftLiteral (.val 0) (.var 0)) = eval sevenEnv (.add (.val 0) (.var 0))

/-
Each constructor pair is definitionally the same computation `eval` would do.
Why is the `val`/`val` case `rfl`, and why are the other pairs `rfl` too?
-/
theorem foldAdd_sound (env : Env) (left right : Expr) :
    eval env (foldAdd left right) = eval env left + eval env right := by
  match left with
  | .val _ =>
    match right with
    | .val _ => rfl
    | .var _ => rfl
    | .add _ _ => rfl
    | .mul _ _ => rfl
  | .var _ => rfl
  | .add _ _ => rfl
  | .mul _ _ => rfl

/-
Same split as `foldAdd_sound`, with multiplication in the value case.
What changes in the goal when both sides are `val`?
-/
theorem foldMul_sound (env : Env) (left right : Expr) :
    eval env (foldMul left right) = eval env left * eval env right := by
  match left with
  | .val _ =>
    match right with
    | .val _ => rfl
    | .var _ => rfl
    | .add _ _ => rfl
    | .mul _ _ => rfl
  | .var _ => rfl
  | .add _ _ => rfl
  | .mul _ _ => rfl

/-
Induct on the expression. The `add` case is `foldAdd_sound` plus the two hypotheses.
Why do you rewrite `eval` once more at the end?
-/
theorem constFold_sound (env : Env) (expression : Expr) :
    eval env (constFold expression) = eval env expression := by
  induction expression with
  | val _ => rfl
  | var _ => rfl
  | add left right leftHypothesis rightHypothesis =>
    rw [constFold, foldAdd_sound, leftHypothesis, rightHypothesis, eval]
  | mul left right leftHypothesis rightHypothesis =>
    rw [constFold, foldMul_sound, leftHypothesis, rightHypothesis, eval]

theorem eval_add_zero (env : Env) (expression : Expr) :
    eval env (.add expression (.val 0)) = eval env expression := by
  rw [eval, eval, Nat.add_zero]

/-
`Nat.add_comm` is not a `simp` lemma. After two `eval` unfolds, which rewrite finishes this?
-/
theorem eval_add_comm (env : Env) (left right : Expr) :
    eval env (.add left right) = eval env (.add right left) := by
  rw [eval, eval, Nat.add_comm]

theorem eval_add_assoc (env : Env) (left middle right : Expr) :
    eval env (.add (.add left middle) right) = eval env (.add left (.add middle right)) := by
  rw [eval, eval, eval, eval, Nat.add_assoc]

theorem eval_zero_add (env : Env) (expression : Expr) :
    eval env (.add (.val 0) expression) = eval env expression := by
  rw [eval, eval, Nat.zero_add]

theorem eval_mul_one (env : Env) (expression : Expr) :
    eval env (.mul expression (.val 1)) = eval env expression := by
  rw [eval, eval, Nat.mul_one]

theorem eval_mul_zero (env : Env) (expression : Expr) :
    eval env (.mul expression (.val 0)) = 0 := by
  rw [eval, eval, Nat.mul_zero]

/-
Compute both sides before you prove the inequality.
`dropLeftLiteral (.val 0) _` agrees with `eval`. Which literal does not, and what are the two `Nat`s?
-/
theorem dropLeftLiteral_counterexample :
    eval sevenEnv (dropLeftLiteral (.val 1) (.var 0))
      ≠ eval sevenEnv (.add (.val 1) (.var 0)) := by
  have leftValue : eval sevenEnv (dropLeftLiteral (.val 1) (.var 0)) = 7 := rfl
  have rightValue : eval sevenEnv (.add (.val 1) (.var 0)) = 8 := rfl
  rw [leftValue, rightValue]
  decide

end MiniVM
