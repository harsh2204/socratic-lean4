/-!
# Week 6 · Lesson 3 — A Verified Optimizer Pass (solution)

`optimize` walks the bytecode from the bottom up. At each instruction it
asks `rewriteHead` whether the instruction and the already-optimized tail
form a window it may replace.

Sound windows:

* `push n; push m; add|mul|sub` constant-folds to a single `push`.
* `load i; push 0; add`, `load i; push 0; sub`, and `load i; push 1; mul`
  drop the identity operand. A `load` always pushes exactly one integer,
  so the following operator cannot underflow.

Two nearby rewrites are not sound, for different reasons.

* Naked `push 0; add` on an empty stack underflows (`none`). The same
  bytes after `push n` are an identity, because `n + 0 = n` and the stack
  was deep enough. This is a stack-shape bug.
* Folding `push n; push m; sub` to `push (m - n)` swaps the operands.
  The machine computes `n - m`. This is an algebraic bug: `5 - 3 = 2`,
  and `3 - 5 = -2`.

One question: which failing test distinguishes the stack-shape bug from
the algebraic bug?

Prelude only (`Init`). No Mathlib and no imports from other weeks.
-/

namespace Week06.VerifiedOptimizer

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

-- Fold only when the window is definitionally safe. The long tail of equations is the windows we refuse to fold.
def rewriteHead : Instr → List Instr → List Instr
  | .push n, .push m :: .add :: rest => .push (n + m) :: rest
  | .push n, .push m :: .mul :: rest => .push (n * m) :: rest
  | .push n, .push m :: .sub :: rest => .push (n - m) :: rest
  | .push n, [] => [.push n]
  | .push n, .push m :: [] => [.push n, .push m]
  | .push n, .push m :: .push k :: rest => [.push n, .push m, .push k] ++ rest
  | .push n, .push m :: .load i :: rest => [.push n, .push m, .load i] ++ rest
  | .push n, .load i :: rest => [.push n, .load i] ++ rest
  | .push n, .add :: rest => [.push n, .add] ++ rest
  | .push n, .mul :: rest => [.push n, .mul] ++ rest
  | .push n, .sub :: rest => [.push n, .sub] ++ rest
  | .load i, .push m :: .add :: rest =>
      if m = 0 then .load i :: rest else [.load i, .push m, .add] ++ rest
  | .load i, .push m :: .sub :: rest =>
      if m = 0 then .load i :: rest else [.load i, .push m, .sub] ++ rest
  | .load i, .push m :: .mul :: rest =>
      if m = 1 then .load i :: rest else [.load i, .push m, .mul] ++ rest
  | .load i, [] => [.load i]
  | .load i, .push m :: [] => [.load i, .push m]
  | .load i, .push m :: .push k :: rest => [.load i, .push m, .push k] ++ rest
  | .load i, .push m :: .load j :: rest => [.load i, .push m, .load j] ++ rest
  | .load i, .load j :: rest => [.load i, .load j] ++ rest
  | .load i, .add :: rest => [.load i, .add] ++ rest
  | .load i, .mul :: rest => [.load i, .mul] ++ rest
  | .load i, .sub :: rest => [.load i, .sub] ++ rest
  | .add, tail => .add :: tail
  | .mul, tail => .mul :: tail
  | .sub, tail => .sub :: tail

theorem exec_load_push_add (env stack : List Int) (i : Nat) (m : Int) (rest : List Instr) :
    exec env (.load i :: .push m :: .add :: rest) stack =
      exec env rest ((readEnv env i + m) :: stack) := rfl
theorem exec_load_push_sub (env stack : List Int) (i : Nat) (m : Int) (rest : List Instr) :
    exec env (.load i :: .push m :: .sub :: rest) stack =
      exec env rest ((readEnv env i - m) :: stack) := rfl
theorem exec_load_push_mul (env stack : List Int) (i : Nat) (m : Int) (rest : List Instr) :
    exec env (.load i :: .push m :: .mul :: rest) stack =
      exec env rest ((readEnv env i * m) :: stack) := rfl
theorem exec_load (env stack : List Int) (i : Nat) (rest : List Instr) :
    exec env (.load i :: rest) stack = exec env rest (readEnv env i :: stack) := rfl

theorem load_add_zero (env stack : List Int) (i : Nat) (rest : List Instr) :
    exec env (.load i :: .push 0 :: .add :: rest) stack = exec env (.load i :: rest) stack := by
  rw [exec_load_push_add, exec_load, Int.add_zero]
theorem load_sub_zero (env stack : List Int) (i : Nat) (rest : List Instr) :
    exec env (.load i :: .push 0 :: .sub :: rest) stack = exec env (.load i :: rest) stack := by
  rw [exec_load_push_sub, exec_load, Int.sub_zero]
theorem load_mul_one (env stack : List Int) (i : Nat) (rest : List Instr) :
    exec env (.load i :: .push 1 :: .mul :: rest) stack = exec env (.load i :: rest) stack := by
  rw [exec_load_push_mul, exec_load, Int.mul_one]

theorem rewrite_load_add (i : Nat) (m : Int) (rest : List Instr) (env stack : List Int) :
    exec env (rewriteHead (.load i) (.push m :: .add :: rest)) stack =
      exec env (.load i :: .push m :: .add :: rest) stack := by
  dsimp only [rewriteHead]
  by_cases hm : m = 0
  · subst hm
    dsimp
    rw [load_add_zero]
  · rw [ite_eq_right hm]
    rfl

theorem rewrite_load_sub (i : Nat) (m : Int) (rest : List Instr) (env stack : List Int) :
    exec env (rewriteHead (.load i) (.push m :: .sub :: rest)) stack =
      exec env (.load i :: .push m :: .sub :: rest) stack := by
  dsimp only [rewriteHead]
  by_cases hm : m = 0
  · subst hm
    dsimp
    rw [load_sub_zero]
  · rw [ite_eq_right hm]
    rfl

theorem rewrite_load_mul (i : Nat) (m : Int) (rest : List Instr) (env stack : List Int) :
    exec env (rewriteHead (.load i) (.push m :: .mul :: rest)) stack =
      exec env (.load i :: .push m :: .mul :: rest) stack := by
  dsimp only [rewriteHead]
  by_cases hm : m = 1
  · subst hm
    dsimp
    rw [load_mul_one]
  · rw [ite_eq_right hm]
    rfl


theorem rewriteHead_correct (instr : Instr) (tail : List Instr) (env stack : List Int) :
    exec env (rewriteHead instr tail) stack = exec env (instr :: tail) stack := by
  cases instr with
  | add => cases tail <;> rfl
  | mul => cases tail <;> rfl
  | sub => cases tail <;> rfl
  | push n =>
    cases tail with
    | nil => rfl
    | cons head rest =>
      cases head with
      | push m =>
        cases rest with
        | nil => rfl
        | cons head2 rest2 => cases head2 <;> rfl
      | load _ => rfl
      | add => rfl
      | mul => rfl
      | sub => rfl
  | load i =>
    cases tail with
    | nil => rfl
    | cons head rest =>
      cases head with
      | load _ => rfl
      | add => rfl
      | mul => rfl
      | sub => rfl
      | push m =>
        cases rest with
        | nil => rfl
        | cons head2 rest2 =>
          cases head2 with
          | push _ => rfl
          | load _ => rfl
          | add => exact rewrite_load_add i m rest2 env stack
          | sub => exact rewrite_load_sub i m rest2 env stack
          | mul => exact rewrite_load_mul i m rest2 env stack

def optimize : List Instr → List Instr
  | [] => []
  | instr :: rest => rewriteHead instr (optimize rest)

theorem exec_cons (env : List Int) (instr : Instr) (rest : List Instr) (stack : List Int) :
    exec env (instr :: rest) stack =
      match step env stack instr with
      | none => none
      | some stack' => exec env rest stack' := rfl

theorem optimize_correct (env : List Int) (program : List Instr) (stack : List Int) :
    exec env (optimize program) stack = exec env program stack := by
  induction program generalizing stack with
  | nil => rfl
  | cons instr rest inductionHypothesis =>
    rw [show optimize (instr :: rest) = rewriteHead instr (optimize rest) from rfl,
        rewriteHead_correct, exec_cons, exec_cons]
    cases step env stack instr with
    | none => rfl
    | some stack' => exact inductionHypothesis stack'

-- Spot the flaw: `push 0; add` deletes nothing unless a value is already on the stack.
theorem bare_push_zero_add_fails :
    exec [] [.push 0, .add] [] = none ∧ exec [] [] [] = some ([] : List Int) := by
  constructor <;> rfl

theorem push_then_zero_add (env stack : List Int) (n : Int) (rest : List Instr) :
    exec env (.push n :: .push 0 :: .add :: rest) stack =
      exec env (.push n :: rest) stack := by
  have hfold :
      exec env (.push n :: .push 0 :: .add :: rest) stack =
        exec env rest ((n + 0) :: stack) := rfl
  have hpush :
      exec env (.push n :: rest) stack = exec env rest (n :: stack) := rfl
  rw [hfold, hpush, Int.add_zero]

-- Spot the flaw: `sub` is not commutative. Which operand is on top of the stack?
theorem swapped_sub_counterexample :
    exec [] [.push 5, .push 3, .sub] [] = some [2] ∧
    exec [] [.push (3 - 5)] [] = some [-2] := by
  constructor <;> rfl


#guard optimize [.push 2, .push 3, .add] = [.push 5]
#guard optimize [.load 0, .push 0, .add] = [.load 0]
#guard optimize [.push 1, .push 2, .push 3, .add] = [.push 1, .push 5]
#guard exec [7] (optimize [.load 0, .push 0, .add, .push 1, .mul]) [] =
  exec [7] [.load 0, .push 0, .add, .push 1, .mul] []

#guard exec [] [.push 0, .add] [] = none
#guard exec [] [.push 0, .add] [5] = some [5]
#guard exec [] [.push 5, .push 3, .sub] [] = some [2]
#guard exec [] [.push (3 - 5)] [] = some [-2]

end Week06.VerifiedOptimizer
