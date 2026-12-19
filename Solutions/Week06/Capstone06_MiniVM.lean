/-!
# Week 6 · Lesson 5 — MiniVM Capstone (solution)

The straight-line compiler grows two constructs.

* `let_ value body` evaluates `value`, pushes it onto the environment, and
  evaluates `body`. `var 0` is that binding; `var 1` is whatever used to be
  `var 0`. Bytecode: `save` then the body then `unsave`. The environment in
  the conclusion is the environment you started with.
* `ifnz condition thenBranch elseBranch` keeps the then-branch when the
  condition is nonzero. The bytecode evaluates both branches and `sel`ects.
  The results agree with `eval` because evaluation is pure and total. The
  same encoding would be wrong if a branch could loop or print.

`optimize` folds literal arithmetic on the source (`2 + 3` becomes `5`)
and leaves `let_` and `ifnz` in place. Then `compile` runs. The finale:

`exec (compile (optimize expression)) env stack = some (eval expression env :: stack, env)`

One question: the straight-line compiler never returned an environment.
Why does this theorem have to?

Prelude only (`Init`). No Mathlib and no imports from other weeks.
-/

namespace Week06.Capstone

inductive Expr where
  | lit : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | let_ : Expr → Expr → Expr
  | ifnz : Expr → Expr → Expr → Expr
deriving Repr, DecidableEq, Inhabited

inductive Instr where
  | push : Int → Instr
  | load : Nat → Instr
  | add
  | mul
  | sub
  | save
  | unsave
  | sel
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
  | .let_ value body, env => eval body (eval value env :: env)
  | .ifnz condition thenBranch elseBranch, env =>
      if eval condition env ≠ 0 then eval thenBranch env else eval elseBranch env

def asLit : Expr → Option Int
  | .lit n => some n
  | .var _ => none
  | .add _ _ => none
  | .mul _ _ => none
  | .sub _ _ => none
  | .let_ _ _ => none
  | .ifnz _ _ _ => none

def foldAdd (left right : Expr) : Expr :=
  match asLit left, asLit right with
  | some n, some m => .lit (n + m)
  | some _, none => .add left right
  | none, some _ => .add left right
  | none, none => .add left right

def foldMul (left right : Expr) : Expr :=
  match asLit left, asLit right with
  | some n, some m => .lit (n * m)
  | some _, none => .mul left right
  | none, some _ => .mul left right
  | none, none => .mul left right

def foldSub (left right : Expr) : Expr :=
  match asLit left, asLit right with
  | some n, some m => .lit (n - m)
  | some _, none => .sub left right
  | none, some _ => .sub left right
  | none, none => .sub left right

def optimize : Expr → Expr
  | .lit n => .lit n
  | .var index => .var index
  | .add left right => foldAdd (optimize left) (optimize right)
  | .mul left right => foldMul (optimize left) (optimize right)
  | .sub left right => foldSub (optimize left) (optimize right)
  | .let_ value body => .let_ (optimize value) (optimize body)
  | .ifnz condition thenBranch elseBranch =>
      .ifnz (optimize condition) (optimize thenBranch) (optimize elseBranch)

def step (env stack : List Int) (instr : Instr) : Option (List Int × List Int) :=
  match instr, stack, env with
  | .push n, stack, env => some (n :: stack, env)
  | .load index, stack, env => some (readEnv env index :: stack, env)
  | .add, b :: a :: rest, env => some ((a + b) :: rest, env)
  | .add, [], _ => none
  | .add, [_], _ => none
  | .mul, b :: a :: rest, env => some ((a * b) :: rest, env)
  | .mul, [], _ => none
  | .mul, [_], _ => none
  | .sub, b :: a :: rest, env => some ((a - b) :: rest, env)
  | .sub, [], _ => none
  | .sub, [_], _ => none
  | .save, value :: rest, env => some (rest, value :: env)
  | .save, [], _ => none
  | .unsave, stack, _ :: env => some (stack, env)
  | .unsave, _, [] => none
  | .sel, elseValue :: thenValue :: condition :: rest, env =>
      some ((if condition ≠ 0 then thenValue else elseValue) :: rest, env)
  | .sel, [], _ => none
  | .sel, [_], _ => none
  | .sel, [_, _], _ => none

def exec : List Instr → List Int → List Int → Option (List Int × List Int)
  | [], env, stack => some (stack, env)
  | instr :: rest, env, stack =>
    match step env stack instr with
    | none => none
    | some (stack', env') => exec rest env' stack'

def compile : Expr → List Instr
  | .lit n => [.push n]
  | .var index => [.load index]
  | .add left right => compile left ++ (compile right ++ [.add])
  | .mul left right => compile left ++ (compile right ++ [.mul])
  | .sub left right => compile left ++ (compile right ++ [.sub])
  | .let_ value body => compile value ++ ([.save] ++ (compile body ++ [.unsave]))
  | .ifnz condition thenBranch elseBranch =>
      compile condition ++ (compile thenBranch ++ (compile elseBranch ++ [.sel]))


theorem exec_nil (env stack : List Int) :
    exec [] env stack = some (stack, env) := rfl

theorem exec_cons (instr : Instr) (rest : List Instr) (env stack : List Int) :
    exec (instr :: rest) env stack =
      match step env stack instr with
      | none => none
      | some (stack', env') => exec rest env' stack' := rfl

theorem exec_append (program1 program2 : List Instr) (env stack : List Int) :
    exec (program1 ++ program2) env stack =
      (exec program1 env stack).bind fun (stack', env') => exec program2 env' stack' := by
  induction program1 generalizing env stack with
  | nil => rw [List.nil_append, exec_nil, Option.bind_some]
  | cons instr rest inductionHypothesis =>
    rw [List.cons_append, exec_cons, exec_cons]
    cases step env stack instr with
    | none => rfl
    | some result =>
      cases result with
      | mk stack' env' => exact inductionHypothesis env' stack'

-- `save` changes the environment the body sees. Why is the environment in the *conclusion* still the one you started with?
theorem compile_correct (expression : Expr) (env stack : List Int) :
    exec (compile expression) env stack = some (eval expression env :: stack, env) := by
  induction expression generalizing env stack with
  | lit n => rfl
  | var index => rfl
  | add left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis]
    change exec (compile right ++ [Instr.add]) env (eval left env :: stack) = _
    rw [exec_append, rightHypothesis]
    change exec [Instr.add] env (eval right env :: eval left env :: stack) = _
    rfl
  | mul left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis]
    change exec (compile right ++ [Instr.mul]) env (eval left env :: stack) = _
    rw [exec_append, rightHypothesis]
    change exec [Instr.mul] env (eval right env :: eval left env :: stack) = _
    rfl
  | sub left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis]
    change exec (compile right ++ [Instr.sub]) env (eval left env :: stack) = _
    rw [exec_append, rightHypothesis]
    change exec [Instr.sub] env (eval right env :: eval left env :: stack) = _
    rfl
  | let_ value body valueHypothesis bodyHypothesis =>
    rw [compile, eval, exec_append, valueHypothesis]
    change exec ([Instr.save] ++ (compile body ++ [Instr.unsave])) env (eval value env :: stack) = _
    rw [exec_append]
    change exec (compile body ++ [Instr.unsave]) (eval value env :: env) stack = _
    rw [exec_append, bodyHypothesis]
    change exec [Instr.unsave] (eval value env :: env) (eval body (eval value env :: env) :: stack) = _
    rfl
  | ifnz condition thenBranch elseBranch conditionHypothesis thenHypothesis elseHypothesis =>
    rw [compile, eval, exec_append, conditionHypothesis]
    change exec (compile thenBranch ++ (compile elseBranch ++ [Instr.sel])) env
      (eval condition env :: stack) = _
    rw [exec_append, thenHypothesis]
    change exec (compile elseBranch ++ [Instr.sel]) env
      (eval thenBranch env :: eval condition env :: stack) = _
    rw [exec_append, elseHypothesis]
    change exec [Instr.sel] env
      (eval elseBranch env :: eval thenBranch env :: eval condition env :: stack) = _
    rfl

theorem foldAdd_eval (left right : Expr) (env : List Int) :
    eval (foldAdd left right) env = eval left env + eval right env := by
  cases left <;> cases right <;> rfl

theorem foldMul_eval (left right : Expr) (env : List Int) :
    eval (foldMul left right) env = eval left env * eval right env := by
  cases left <;> cases right <;> rfl

theorem foldSub_eval (left right : Expr) (env : List Int) :
    eval (foldSub left right) env = eval left env - eval right env := by
  cases left <;> cases right <;> rfl

theorem optimize_eval (expression : Expr) (env : List Int) :
    eval (optimize expression) env = eval expression env := by
  induction expression generalizing env with
  | lit n => rfl
  | var index => rfl
  | add left right leftHypothesis rightHypothesis =>
    rw [optimize, foldAdd_eval, leftHypothesis, rightHypothesis, eval]
  | mul left right leftHypothesis rightHypothesis =>
    rw [optimize, foldMul_eval, leftHypothesis, rightHypothesis, eval]
  | sub left right leftHypothesis rightHypothesis =>
    rw [optimize, foldSub_eval, leftHypothesis, rightHypothesis, eval]
  | let_ value body valueHypothesis bodyHypothesis =>
    rw [optimize, eval, eval, valueHypothesis, bodyHypothesis]
  | ifnz condition thenBranch elseBranch conditionHypothesis thenHypothesis elseHypothesis =>
    rw [optimize, eval, eval, conditionHypothesis, thenHypothesis, elseHypothesis]

-- The finale is one rewrite of two lemmas you already proved. Which direction does `optimize_eval` have to point?
theorem pipeline_correct (expression : Expr) (env stack : List Int) :
    exec (compile (optimize expression)) env stack = some (eval expression env :: stack, env) := by
  rw [compile_correct, optimize_eval]

#guard eval (.let_ (.lit 3) (.add (.var 0) (.var 1))) [10] = 13
#guard eval (.ifnz (.lit 0) (.lit 1) (.lit 9)) [] = 9
#guard eval (.ifnz (.lit 2) (.lit 1) (.lit 9)) [] = 1
#guard optimize (.add (.lit 2) (.lit 3)) = .lit 5
#guard exec (compile (.let_ (.lit 4) (.mul (.var 0) (.var 0)))) [] [] = some ([16], [])
#guard exec (compile (optimize (.add (.add (.lit 1) (.lit 2)) (.var 0)))) [10] [] = some ([13], [10])

#guard eval (.let_ (.lit 1) (.let_ (.lit 2) (.add (.var 0) (.var 1)))) [] = 3
#guard exec (compile (.ifnz (.lit 0) (.lit 7) (.var 0))) [4] [] = some ([4], [4])
#guard optimize (.mul (.lit 6) (.lit 7)) = .lit 42

end Week06.Capstone
