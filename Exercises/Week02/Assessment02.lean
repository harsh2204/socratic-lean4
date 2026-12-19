import Init

/-!
Quick read — A peephole is a small pattern in the code. Check a replacement
locally before reasoning about the whole tree.

# Week 2 · Assessment — Induction, accumulators, automation, and a peephole

Same `Expr` as Lesson 04, copied so this file builds alone.

You prove four things you have already practiced, on one language:

1. `n + n = n * 2` by induction (`add_self`).
2. A tail-recursive evaluator agrees with a straight sum (`evalAcc_spec`),
   which needs `generalizing`.
3. A peephole that rewrites `var i + var i` into `var i * 2`, plus constant folding,
   preserves `eval` (`peepholeAdd_sound`, `optimize_sound`).
4. `mulAsAdd` sends `3 * 3` to `3 + 3`. It happens to agree on `2 * 2`.
   That agreement is not soundness. Exhibit the split (`badMul_counterexample`).

`arith_bound` is the automation beat: linear inequality, so `omega`, not another induction.
`omega` uses `propext`, `Classical.choice`, and `Quot.sound`. The other proofs here do not.

Replace each `sorry`.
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

/-- `var i + var i` becomes `var i * 2`. Every other pair is `foldAdd`. -/
def peepholeAdd (left right : Expr) : Expr :=
  match left with
  | .var leftIndex =>
    match right with
    | .var rightIndex =>
      if leftIndex = rightIndex then .mul (.var leftIndex) (.val 2)
      else .add (.var leftIndex) (.var rightIndex)
    | .val value => foldAdd left (.val value)
    | .add leftChild rightChild => foldAdd left (.add leftChild rightChild)
    | .mul leftChild rightChild => foldAdd left (.mul leftChild rightChild)
  | .val value => foldAdd (.val value) right
  | .add leftChild rightChild => foldAdd (.add leftChild rightChild) right
  | .mul leftChild rightChild => foldAdd (.mul leftChild rightChild) right

def optimize : Expr → Expr
  | .val n => .val n
  | .var index => .var index
  | .add left right => peepholeAdd (optimize left) (optimize right)
  | .mul left right => foldMul (optimize left) (optimize right)

def sumEvals (env : Env) : List Expr → Nat
  | [] => 0
  | expression :: rest => eval env expression + sumEvals env rest

def evalAcc (env : Env) (acc : Nat) : List Expr → Nat
  | [] => acc
  | expression :: rest => evalAcc env (acc + eval env expression) rest

/-- Root-only bug: replace a product by a sum. -/
def badMulToAdd : Expr → Expr
  | .mul left right => .add left right
  | .val n => .val n
  | .var index => .var index
  | .add left right => .add left right

def accidental : Expr := .mul (.val 2) (.val 2)

def counterexampleExpr : Expr := .mul (.val 3) (.val 3)

def sampleEnv : Env := fun _ => 0

#guard optimize (.add (.var 1) (.var 1)) = .mul (.var 1) (.val 2)
#guard optimize (.add (.var 1) (.var 2)) = .add (.var 1) (.var 2)
#guard optimize (.add (.val 2) (.val 3)) = .val 5
#guard eval (fun index => index + 3) (optimize (.add (.var 1) (.var 1))) = 8
#guard evalAcc (fun _ => 1) 10 [.val 2, .var 0] = 13
#guard eval sampleEnv (badMulToAdd accidental) = eval sampleEnv accidental
#guard eval sampleEnv (badMulToAdd counterexampleExpr) = 6
#guard eval sampleEnv counterexampleExpr = 9

/-
The successor step is not `rfl`: `n + 0` is not the computation rule you need first.
`Nat.succ_mul` turns the right-hand side into `n * 2 + 2`.
What do `Nat.succ_add` and `Nat.add_succ` do to the left-hand side?
-/
theorem add_self (n : Nat) : n + n = n * 2 := by
  sorry

/-
`n ≤ n + n` is linear. You may induct, but you do not need to.
Which tactic is the one that owns this goal, and which standard axioms does its proof use?
-/
theorem arith_bound (n : Nat) : n ≤ n + n := by
  sorry

/-
The recursive call stores `acc + eval env expression`, not `acc`.
Without `generalizing acc`, which call is the hypothesis about, and which call is the goal about?
-/
theorem evalAcc_spec (env : Env) (acc : Nat) (expressions : List Expr) :
    evalAcc env acc expressions = acc + sumEvals env expressions := by
  sorry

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
Only the `var`/`var` branch is not `foldAdd_sound`.
When the indices differ, unfolding `eval` is enough.
When they agree, `add_self` is the arithmetic. Which lemma turns `i = j` into
`ite` reducing to the `mul` branch (`ite_eq_left` / `ite_eq_right`)?
-/
theorem peepholeAdd_sound (env : Env) (left right : Expr) :
    eval env (peepholeAdd left right) = eval env left + eval env right := by
  sorry

/-
Same skeleton as `constFold_sound`. The `add` node uses `peepholeAdd_sound`.
The `mul` node uses `foldMul_sound`. Why is there nothing new to induct on inside `peepholeAdd`?
-/
theorem optimize_sound (env : Env) (expression : Expr) :
    eval env (optimize expression) = eval env expression := by
  sorry

theorem badMul_agrees_on_two :
    eval sampleEnv (badMulToAdd accidental) = eval sampleEnv accidental := rfl

/-
`2 * 2 = 2 + 2`, so the bug hides on that input. `3 * 3` does not.
What are the two values, and which tactic closes `6 ≠ 9`?
-/
theorem badMul_counterexample :
    eval sampleEnv (badMulToAdd counterexampleExpr) ≠ eval sampleEnv counterexampleExpr := by
  sorry

end MiniVM
