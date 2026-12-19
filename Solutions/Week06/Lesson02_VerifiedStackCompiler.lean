/-!
# Week 6 · Lesson 2 — A Verified Stack Compiler (solution)

Compile an expression to stack bytecode and prove it agrees with `eval`
on every environment and every incoming stack:

`exec env (compile expression) stack = some (eval expression env :: stack)`

The inductive step is not a walk over instructions. It is the concatenation lemma

`exec env (program1 ++ program2) stack = (exec env program1 stack).bind (exec env program2)`

Push compiles to `push`, a variable to `load`, and `a + b` to
`compile a ++ (compile b ++ [add])`. The right operand sits above the left
on the stack, so `add` computes `left + right`.

An index past the end of `env` reads as `0`, matching `eval`.
Prelude only (`Init`). No Mathlib and no imports from other weeks.
-/

namespace Week06.VerifiedStackCompiler

inductive Expr where
  | lit : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
deriving Repr, DecidableEq, Inhabited

inductive Instr where
  | push : Int → Instr
  | load : Nat → Instr
  | add
  | mul
  | sub
deriving Repr, DecidableEq, Inhabited

def readEnv : List Int → Nat → Int
  | [], _ => 0
  | head :: _, 0 => head
  | _ :: tail, n + 1 => readEnv tail n

def eval : Expr → List Int → Int
  | .lit n, _ => n
  | .var i, env => readEnv env i
  | .add a b, env => eval a env + eval b env
  | .mul a b, env => eval a env * eval b env
  | .sub a b, env => eval a env - eval b env

def step (env : List Int) : List Int → Instr → Option (List Int)
  | stack, .push n => some (n :: stack)
  | stack, .load i => some (readEnv env i :: stack)
  | [], .add => none
  | [_], .add => none
  | b :: a :: rest, .add => some ((a + b) :: rest)
  | [], .mul => none
  | [_], .mul => none
  | b :: a :: rest, .mul => some ((a * b) :: rest)
  | [], .sub => none
  | [_], .sub => none
  | b :: a :: rest, .sub => some ((a - b) :: rest)

def exec (env : List Int) : List Instr → List Int → Option (List Int)
  | [], stack => some stack
  | instr :: rest, stack =>
    match step env stack instr with
    | none => none
    | some stack' => exec env rest stack'

def compile : Expr → List Instr
  | .lit n => [.push n]
  | .var i => [.load i]
  | .add a b => compile a ++ (compile b ++ [.add])
  | .mul a b => compile a ++ (compile b ++ [.mul])
  | .sub a b => compile a ++ (compile b ++ [.sub])

theorem exec_nil (env stack : List Int) : exec env [] stack = some stack := rfl

theorem exec_cons (env : List Int) (instr : Instr) (rest : List Instr) (stack : List Int) :
    exec env (instr :: rest) stack =
      match step env stack instr with
      | none => none
      | some stack' => exec env rest stack' := rfl

-- One question: the first program can fail. What must the concatenation lemma return then?
theorem exec_append (env : List Int) (program1 program2 : List Instr) (stack : List Int) :
    exec env (program1 ++ program2) stack =
      (exec env program1 stack).bind (exec env program2) := by
  induction program1 generalizing stack with
  | nil =>
    rw [List.nil_append, exec_nil, Option.bind_some]
  | cons instr rest inductionHypothesis =>
    rw [List.cons_append, exec_cons, exec_cons]
    cases step env stack instr with
    | none => rfl
    | some stack' =>
      exact inductionHypothesis stack'


-- Induction is on the expression, not the bytecode. Which lemma turns `++` into a stack hand-off?
theorem compile_correct (expression : Expr) (env stack : List Int) :
    exec env (compile expression) stack = some (eval expression env :: stack) := by
  induction expression generalizing stack with
  | lit n => rfl
  | var i => rfl
  | add left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis, Option.bind_some,
        exec_append, rightHypothesis, Option.bind_some]
    rfl
  | mul left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis, Option.bind_some,
        exec_append, rightHypothesis, Option.bind_some]
    rfl
  | sub left right leftHypothesis rightHypothesis =>
    rw [compile, eval, exec_append, leftHypothesis, Option.bind_some,
        exec_append, rightHypothesis, Option.bind_some]
    rfl


#guard exec [10] (compile (Expr.add (.lit 2) (.var 0))) [] = some [12]
#guard exec [8] (compile (Expr.sub (.var 0) (.lit 1))) [] = some [7]

#guard compile (Expr.add (.lit 2) (.lit 3)) = [.push 2, .push 3, .add]
#guard exec [] (compile (Expr.mul (.lit 6) (.lit 7))) [1] = some [42, 1]
#guard eval (Expr.var 5) [] = 0
#guard exec [] [.push 1, .add] [] = none

end Week06.VerifiedStackCompiler
