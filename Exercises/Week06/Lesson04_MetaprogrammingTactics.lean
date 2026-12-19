import Lean

/-!
Quick read — A macro expands syntax. A tactic builds a proof for Lean to check. A
successful tactic can leave the goal unchanged, so count attempts.

# Week 6 · Lesson 4 — Tactics, Macros, and a Bridge to Mathlib (exercise)

Replace each `sorry`. The definitions are complete, and the `#guard`
lines check them. The notation macros are finished. `vm_step` and
`crush_vm` are stubs: replace `skip` so the concrete goals close.

The concrete VM goals in this file all ask the same question: unfold one
step and see if the goal is `rfl`. A tactic is a Lean program that builds
that proof for you.

`vm[...]` is custom syntax. `macro_rules` turns it into a `List Instr`.
`vm_step` is itself a tactic macro. `crush_vm`, written with `elab`, repeats
a round of VM simplification and case splitting at most eight times.
On a stuck goal, `repeat` around a `try` can keep succeeding without progress.

`crush_vm` closes

`exec [10] (compile (Expr.add (.lit 2) (.var 0))) [] = some [12]`

It does not close `compile_correct`. That goal quantifies over every
expression. `simp` can unfold a concrete program; it cannot invent the
induction or the concatenation lemma.

## Bridge to Mathlib

This file imports `Lean` for the elaborator and otherwise uses `Init`.
Mathlib is the next library, not a different logic.

* `exact?` searches for a lemma that closes the goal.
* `apply?` searches for a lemma that applies and leaves subgoals.
* `ring` normalizes polynomial equalities over commutative rings.
* `linarith` discharges linear arithmetic over ordered rings.
* Loogle (https://loogle.lean-lang.org) finds a lemma from the shape of its
  type, for example `?a + 0 = ?a`.

Search can find existing lemmas, including ones about integers. For a new
machine instruction, which fact might you need to prove yourself first?
-/

namespace Week06.Metaprogramming

inductive Instr where
  | push : Int → Instr
  | load : Nat → Instr
  | add
  | mul
  | sub
deriving Repr, DecidableEq, Inhabited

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
  | .var index, environment => readEnv environment index
  | .add left right, environment => eval left environment + eval right environment
  | .mul left right, environment => eval left environment * eval right environment
  | .sub left right, environment => eval left environment - eval right environment

def step (environment : List Int) : List Int → Instr → Option (List Int)
  | stack, .push n => some (n :: stack)
  | stack, .load index => some (readEnv environment index :: stack)
  | [], .add => none
  | [_], .add => none
  | second :: first :: rest, .add => some ((first + second) :: rest)
  | [], .mul => none
  | [_], .mul => none
  | second :: first :: rest, .mul => some ((first * second) :: rest)
  | [], .sub => none
  | [_], .sub => none
  | second :: first :: rest, .sub => some ((first - second) :: rest)

def exec (environment : List Int) : List Instr → List Int → Option (List Int)
  | [], stack => some stack
  | instruction :: rest, stack =>
    match step environment stack instruction with
    | none => none
    | some stack' => exec environment rest stack'

def compile : Expr → List Instr
  | .lit n => [.push n]
  | .var index => [.load index]
  | .add left right => compile left ++ (compile right ++ [.add])
  | .mul left right => compile left ++ (compile right ++ [.mul])
  | .sub left right => compile left ++ (compile right ++ [.sub])

declare_syntax_cat vmInstr
syntax "push" term : vmInstr
syntax "load" term : vmInstr
syntax "add" : vmInstr
syntax "mul" : vmInstr
syntax "sub" : vmInstr

syntax "vm[" vmInstr,* "]" : term

macro_rules
  | `(vm[]) => `(List.nil (α := Instr))
  | `(vm[push $n]) => `(List.cons (Instr.push $n) List.nil)
  | `(vm[push $n, $rest,*]) => `(List.cons (Instr.push $n) vm[$rest,*])
  | `(vm[load $i]) => `(List.cons (Instr.load $i) List.nil)
  | `(vm[load $i, $rest,*]) => `(List.cons (Instr.load $i) vm[$rest,*])
  | `(vm[add]) => `(List.cons Instr.add List.nil)
  | `(vm[add, $rest,*]) => `(List.cons Instr.add vm[$rest,*])
  | `(vm[mul]) => `(List.cons Instr.mul List.nil)
  | `(vm[mul, $rest,*]) => `(List.cons Instr.mul vm[$rest,*])
  | `(vm[sub]) => `(List.cons Instr.sub List.nil)
  | `(vm[sub, $rest,*]) => `(List.cons Instr.sub vm[$rest,*])

#guard vm[push 2, push 3, add] = [Instr.push 2, Instr.push 3, Instr.add]
#guard exec [] vm[push 2, push 3, add] [] = some [5]

-- `vm_step` is syntax plus `macro_rules`. Replace `skip` with one VM step:
-- unfold `exec`, `step`, `readEnv`, `compile`, and `eval`, then `try rfl`.
syntax "vm_step" : tactic
macro_rules
  | `(tactic| vm_step) => `(tactic| skip)

-- `crush_vm` has to look at the goal list and stop, so it is an elaborator.
-- Repeat `vm_step` a bounded number of times, and `split` when a `match` is stuck.
-- An unbounded `repeat` of a `try` that always succeeds never returns.
elab "crush_vm" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| skip))

theorem push_add_concrete :
    exec [] vm[push 2, push 3, add] [] = some [5] := by
  sorry

theorem load_sub_concrete :
    exec [10] vm[load 0, push 1, sub] [] = some [9] := by
  sorry

theorem compiled_concrete :
    exec [10] (compile (Expr.add (.lit 2) (.var 0))) [] = some [12] := by
  sorry

macro "vm_rfl" : tactic => `(tactic| vm_step)

theorem vm_rfl_closes_a_push :
    exec [] vm[push 7] [] = some [7] := by
  sorry

end Week06.Metaprogramming
