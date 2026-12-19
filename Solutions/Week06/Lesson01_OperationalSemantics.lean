/-!
# Week 6 · Lesson 1 — Operational Semantics (solution)

MiniVM's source language is expressions plus straight-line statements.
This lesson pins down what those programs mean, before any compiler runs.

`eval` is a function, so two runs cannot disagree. `EvalRel` is a relation:
determinism is a theorem you still have to prove. One question before the
rules: if two derivations end at `n` and `m`, what lets a later pass treat
that integer as *the* value?

`Step` is small-step and call-by-value, left to right. Literals are stuck.
A variable loads `readEnv`, and an index past the end of the environment is
`0` — the same default `eval` uses. Every later pass inherits that choice.

`skip`, `assign`, and `seq` update the environment. Their big-step relation
is deterministic because expression evaluation is.

Prelude only (`Init`). No Mathlib and no imports from other weeks, so this
file also loads on its own in the Lean 4 web editor.
-/

namespace Week06.OperationalSemantics

inductive Expr where
  | lit : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
deriving Repr, DecidableEq, Inhabited

def readEnv : List Int → Nat → Int
  | [], _ => 0
  | head :: _, 0 => head
  | _ :: tail, index + 1 => readEnv tail index

def eval : Expr → List Int → Int
  | .lit n, _ => n
  | .var index, env => readEnv env index
  | .add left right, env => eval left env + eval right env
  | .mul left right, env => eval left env * eval right env
  | .sub left right, env => eval left env - eval right env

inductive EvalRel : Expr → List Int → Int → Prop where
  | lit (n : Int) (env : List Int) : EvalRel (.lit n) env n
  | var (index : Nat) (env : List Int) : EvalRel (.var index) env (readEnv env index)
  | add {left right : Expr} {env : List Int} {n m : Int} :
      EvalRel left env n → EvalRel right env m → EvalRel (.add left right) env (n + m)
  | mul {left right : Expr} {env : List Int} {n m : Int} :
      EvalRel left env n → EvalRel right env m → EvalRel (.mul left right) env (n * m)
  | sub {left right : Expr} {env : List Int} {n m : Int} :
      EvalRel left env n → EvalRel right env m → EvalRel (.sub left right) env (n - m)

/-- Two big-step derivations of the same expression yield the same integer. -/
-- One question: which rule is the one that could have produced two different integers, and why does it not?
theorem evalRel_deterministic {expression : Expr} {env : List Int} {n m : Int}
    (first : EvalRel expression env n) (second : EvalRel expression env m) : n = m := by
  induction first generalizing m with
  | lit => cases second; rfl
  | var => cases second; rfl
  | add _ _ leftHypothesis rightHypothesis =>
    cases second with
    | add leftDerivation rightDerivation =>
      rw [leftHypothesis leftDerivation, rightHypothesis rightDerivation]
  | mul _ _ leftHypothesis rightHypothesis =>
    cases second with
    | mul leftDerivation rightDerivation =>
      rw [leftHypothesis leftDerivation, rightHypothesis rightDerivation]
  | sub _ _ leftHypothesis rightHypothesis =>
    cases second with
    | sub leftDerivation rightDerivation =>
      rw [leftHypothesis leftDerivation, rightHypothesis rightDerivation]

theorem evalRel_complete (expression : Expr) (env : List Int) :
    EvalRel expression env (eval expression env) := by
  induction expression with
  | lit n => exact .lit n env
  | var index => exact .var index env
  | add left right leftHypothesis rightHypothesis => exact .add leftHypothesis rightHypothesis
  | mul left right leftHypothesis rightHypothesis => exact .mul leftHypothesis rightHypothesis
  | sub left right leftHypothesis rightHypothesis => exact .sub leftHypothesis rightHypothesis

theorem evalRel_sound {expression : Expr} {env : List Int} {n : Int}
    (derivation : EvalRel expression env n) : n = eval expression env := by
  exact evalRel_deterministic derivation (evalRel_complete expression env)

inductive Step (env : List Int) : Expr → Expr → Prop where
  | var (index : Nat) : Step env (.var index) (.lit (readEnv env index))
  | addLit (n m : Int) : Step env (.add (.lit n) (.lit m)) (.lit (n + m))
  | mulLit (n m : Int) : Step env (.mul (.lit n) (.lit m)) (.lit (n * m))
  | subLit (n m : Int) : Step env (.sub (.lit n) (.lit m)) (.lit (n - m))
  | addLeft {left left' right : Expr} :
      Step env left left' → Step env (.add left right) (.add left' right)
  | addRight {n : Int} {right right' : Expr} :
      Step env right right' → Step env (.add (.lit n) right) (.add (.lit n) right')
  | mulLeft {left left' right : Expr} :
      Step env left left' → Step env (.mul left right) (.mul left' right)
  | mulRight {n : Int} {right right' : Expr} :
      Step env right right' → Step env (.mul (.lit n) right) (.mul (.lit n) right')
  | subLeft {left left' right : Expr} :
      Step env left left' → Step env (.sub left right) (.sub left' right)
  | subRight {n : Int} {right right' : Expr} :
      Step env right right' → Step env (.sub (.lit n) right) (.sub (.lit n) right')

theorem step_preserves {env : List Int} {expression expression' : Expr}
    (stepDerivation : Step env expression expression') :
    eval expression' env = eval expression env := by
  induction stepDerivation with
  | var index => rfl
  | addLit n m => rfl
  | mulLit n m => rfl
  | subLit n m => rfl
  | addLeft _ inductionHypothesis => simp only [eval, inductionHypothesis]
  | addRight _ inductionHypothesis => simp only [eval, inductionHypothesis]
  | mulLeft _ inductionHypothesis => simp only [eval, inductionHypothesis]
  | mulRight _ inductionHypothesis => simp only [eval, inductionHypothesis]
  | subLeft _ inductionHypothesis => simp only [eval, inductionHypothesis]
  | subRight _ inductionHypothesis => simp only [eval, inductionHypothesis]

-- A literal is a value. One question: which `Step` constructor could possibly apply to it?
theorem literal_does_not_step (env : List Int) (n : Int) (nextExpression : Expr) :
    ¬ Step env (.lit n) nextExpression := by
  intro stepDerivation
  cases stepDerivation

-- `addLeft` and `addRight` look like they could both fire. Why can't they?
theorem step_deterministic {env : List Int} {expression left right : Expr}
    (first : Step env expression left) (second : Step env expression right) : left = right := by
  induction first generalizing right with
  | var index => cases second; rfl
  | addLit n m =>
    cases second with
    | addLit => rfl
    | addLeft stepLeft => cases stepLeft
    | addRight stepRight => cases stepRight
  | mulLit n m =>
    cases second with
    | mulLit => rfl
    | mulLeft stepLeft => cases stepLeft
    | mulRight stepRight => cases stepRight
  | subLit n m =>
    cases second with
    | subLit => rfl
    | subLeft stepLeft => cases stepLeft
    | subRight stepRight => cases stepRight
  | addLeft stepLeft inductionHypothesis =>
    cases second with
    | addLit => cases stepLeft
    | addLeft stepLeft' =>
      have := inductionHypothesis stepLeft'
      rw [this]
    | addRight stepRight => cases stepLeft
  | addRight stepRight inductionHypothesis =>
    cases second with
    | addLit => cases stepRight
    | addLeft stepLeft => cases stepLeft
    | addRight stepRight' =>
      have := inductionHypothesis stepRight'
      rw [this]
  | mulLeft stepLeft inductionHypothesis =>
    cases second with
    | mulLit => cases stepLeft
    | mulLeft stepLeft' =>
      have := inductionHypothesis stepLeft'
      rw [this]
    | mulRight stepRight => cases stepLeft
  | mulRight stepRight inductionHypothesis =>
    cases second with
    | mulLit => cases stepRight
    | mulLeft stepLeft => cases stepLeft
    | mulRight stepRight' =>
      have := inductionHypothesis stepRight'
      rw [this]
  | subLeft stepLeft inductionHypothesis =>
    cases second with
    | subLit => cases stepLeft
    | subLeft stepLeft' =>
      have := inductionHypothesis stepLeft'
      rw [this]
    | subRight stepRight => cases stepLeft
  | subRight stepRight inductionHypothesis =>
    cases second with
    | subLit => cases stepRight
    | subLeft stepLeft => cases stepLeft
    | subRight stepRight' =>
      have := inductionHypothesis stepRight'
      rw [this]

inductive Stmt where
  | skip
  | assign (index : Nat) (value : Expr)
  | seq (first second : Stmt)
deriving Repr, DecidableEq, Inhabited

def assignStore : List Int → Nat → Int → List Int
  | [], 0, value => [value]
  | [], index + 1, value => 0 :: assignStore [] index value
  | _ :: tail, 0, value => value :: tail
  | head :: tail, index + 1, value => head :: assignStore tail index value

def runStmt : Stmt → List Int → List Int
  | .skip, env => env
  | .assign index value, env => assignStore env index (eval value env)
  | .seq first second, env => runStmt second (runStmt first env)

inductive ExecStmt : Stmt → List Int → List Int → Prop where
  | skip (env : List Int) : ExecStmt .skip env env
  | assign {index : Nat} {env : List Int} {value : Expr} {n : Int} :
      EvalRel value env n → ExecStmt (.assign index value) env (assignStore env index n)
  | seq {first second : Stmt} {env middle final : List Int} :
      ExecStmt first env middle → ExecStmt second middle final →
      ExecStmt (.seq first second) env final

-- Assignments are deterministic only because `EvalRel` is. Where does that fact enter the proof?
theorem execStmt_deterministic {statement : Stmt} {env final1 final2 : List Int}
    (first : ExecStmt statement env final1) (second : ExecStmt statement env final2) :
    final1 = final2 := by
  induction first generalizing final2 with
  | skip => cases second; rfl
  | assign valueDerivation =>
    cases second with
    | assign valueDerivation' =>
      rw [evalRel_deterministic valueDerivation valueDerivation']
  | seq _ _ firstHypothesis secondHypothesis =>
    cases second with
    | seq firstDerivation secondDerivation =>
      have middleEqual := firstHypothesis firstDerivation
      subst middleEqual
      exact secondHypothesis secondDerivation

theorem execStmt_complete (statement : Stmt) (env : List Int) :
    ExecStmt statement env (runStmt statement env) := by
  induction statement generalizing env with
  | skip => exact .skip env
  | assign index value => exact .assign (evalRel_complete value env)
  | seq first second firstHypothesis secondHypothesis =>
    exact .seq (firstHypothesis env) (secondHypothesis (runStmt first env))

theorem execStmt_sound {statement : Stmt} {env final : List Int}
    (derivation : ExecStmt statement env final) : final = runStmt statement env := by
  exact execStmt_deterministic derivation (execStmt_complete statement env)

#guard eval (Expr.add (.lit 2) (.var 0)) [10] = 12
#guard runStmt (.seq (.assign 0 (.lit 4)) (.assign 1 (.var 0))) [0, 0] = [4, 4]
#guard runStmt (.assign 3 (.lit 9)) [] = [0, 0, 0, 9]

end Week06.OperationalSemantics
