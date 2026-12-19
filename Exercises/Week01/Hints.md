# Week 1 hints

Tiered hints for the exercise stubs. Each tier is a question or a
strategy, not a finished term. The solution key is `Solutions/`.

# lesson01

## fst3

### Hint 1

A triple `(a, b, c)` is a pair whose second component is itself a pair. Which projection reads the outer first component?

### Hint 2

You do not need `match`. The product API has `.1` and `.2`.

### Hint 3

The body is one projection. It does not mention `b` or `c`.

## safeHead

### Hint 1

How many ways can a list be built? Your match needs one arm per constructor.

### Hint 2

The empty arm cannot invent an element. Which `Option` constructor means "absent"?

### Hint 3

The non-empty arm looks like `x :: _`. Wrap `x` in `some`. Leave the tail unused.

## nextLight

### Hint 1

The cycle in the comment is the spec. Write one arm per constructor, including the one that returns to red.

### Hint 2

Pattern-match on the light. The type `Traffic → Traffic` will reject a missing arm before any guard runs.

### Hint 3

`.red` goes to `.green`, `.green` goes to `.yellow`, `.yellow` goes to `.red`.

## mapOption

### Hint 1

`Option` has two constructors. What should happen to `none` if there is no value to feed `f`?

### Hint 2

On `some a`, you may use `f`. The result still has to be an `Option`.

### Hint 3

Return `none` unchanged. Return `some (f a)` when a value is present.

## select

### Hint 1

Lists are recursive. The empty list is the base. The cons case decides whether to keep the head, then calls `select` on the tail.

### Hint 2

`p x` is already a `Bool`. `if` can branch on it directly.

### Hint 3

Keep the head with `x :: select p xs`. Drop it by returning only `select p xs`.

# lesson02

## eqRefl

### Hint 1

The goal is an equation whose two sides are the same term. Which tactic closes a definitional equation?

### Hint 2

You do not need `rw`. Nothing has to be rewritten.

### Hint 3

Look for the tactic whose name abbreviates reflexivity.

## exactDemo

### Hint 1

You already have a term whose type is the goal. Which tactic hands that term over?

### Hint 2

The hypothesis is named in the signature. Use that name.

### Hint 3

`exact` the hypothesis. Do not introduce another one.

## modusPonens

### Hint 1

`hpq` is a function. What is its argument type, and which hypothesis has that type?

### Hint 2

Applying `hpq` to `hp` builds a term of type `q`. The goal is `q`.

### Hint 3

Hand the result of applying the implication to its input directly to the goal.

## andSwap

### Hint 1

A proof of `∧` is a pair. You already have both components inside `h`. The goal wants them in the other order.

### Hint 2

`And.left` and `And.right` project a conjunction. `And.intro` builds one.

### Hint 3

Introduce the right projection first and the left projection second.

## curry

### Hint 1

`h` expects one argument: a proof of `p ∧ q`. You have `hp` and `hq` separately.

### Hint 2

Build the pair first, then hand it to `h`.

### Hint 3

`And.intro hp hq` is the argument of `h`.

## uncurry

### Hint 1

`h` is a function of two arguments. `hpq` packages both proofs.

### Hint 2

Project the conjunction, then apply `h` to the two projections.

### Hint 3

The term is `h` applied to `And.left hpq` and then to `And.right hpq`.

## falseElim

### Hint 1

`False` has no constructors. There is a recursor that turns a proof of `False` into any type.

### Hint 2

Look for `False.elim`. It takes the proof of `False` and produces the goal.

### Hint 3

Supply the impossible hypothesis to the eliminator and let the goal determine its result type.

## notFalse

### Hint 1

`¬False` means `False → False`. A function needs a name for its argument.

### Hint 2

`intro` names that argument. After `intro`, the goal is `False` and you have a hypothesis of type `False`.

### Hint 3

After naming the input, compare its type to the remaining goal.

## fstOfAnd

### Hint 1

The goal is only `p`. The proof of `q` is irrelevant.

### Hint 2

`And.left` forgets the right component.

### Hint 3

Project the first component, then use the tactic that supplies a value of exactly the goal type.

# lesson03

## not_not

### Hint 1

`Bool` has two values. You do not need a lemma from the library.

### Hint 2

`cases b` splits the goal into `false` and `true`. Each side computes.

### Hint 3

After the split, `rfl` closes both arms. The combinator `<;>` applies one tactic to every arm.

## and_comm

### Hint 1

Two booleans give four combinations. `cases` works on each variable.

### Hint 2

Split both input values so that both uses of `&&` can compute.

### Hint 3

Use `<;>` to apply the second split in both branches. Each resulting equality should compute.

## double_add_zero

### Hint 1

`double` does not know about `+ 0`. First make the argument `n`, then unfold `double`.

### Hint 2

`Nat.add_zero` is the equation `n + 0 = n`. `calc` can show the intermediate `double n`.

### Hint 3

Rewrite the argument in a calc step. The definition of double explains the next equality.

## eq_symm

### Hint 1

The goal mentions `a`, and `h` says what `a` equals.

### Hint 2

`rw [h]` rewrites `a` to `b` in the goal `b = a`.

### Hint 3

One `rw [h]` leaves `b = b`, which closes by reflexivity.

## eq_trans

### Hint 1

You have a path `a = b` and `b = c`. Rewrite the goal along that path.

### Hint 2

`rw` accepts several lemmas. The order is the order of the path.

### Hint 3

Start with the equality whose left side is a, then use the equality about b.

## append_step

### Hint 1

Do not induct. The hypothesis `h` is the tail fact. You only need the cons step.

### Hint 2

By definition, `append (x :: xs) []` is `x :: append xs []`. Point `rw` at `h` after that.

### Hint 3

`calc` from `append (x :: xs) []` to `x :: append xs []` by `rfl`, then `rw [h]`.

## incr_ignores_plus_zero

### Hint 1

`incr (some m)` computes to `some (m + 1)` even when `m` is a variable. `n + 0` is noise around `n`.

### Hint 2

Rewrite with `Nat.add_zero` before you ask `rfl` to unfold `incr`.

### Hint 3

`calc` through `incr (some n)`, then `rfl`.

# lesson04

## addZero_sound

### Hint 1

Unfold `addZero` and the `add` arm of `eval` by computation, not by a library search.

### Hint 2

After unfolding, look for `eval e + 0`. What does adding zero on the right do?

### Hint 3

`calc` three lines: unfold `addZero`, unfold `eval` of a numeral, then `rw [Nat.add_zero]`.

## mulOne_not_addSelf

### Hint 1

Do not prove the universal claim. Assume it and pick one expression where the two sides differ.

### Hint 2

Try `.num 1`. Compute both sides on paper before you write the tactic.

### Hint 3

`intro claim`, specialize at `.num 1`, and `cases` the resulting equality of different numerals.

## dec_inc_not_id

### Hint 1

The guard `step (step 0 .dec) .inc == 1` is the counterexample. A universal claim that fails at `0` is false.

### Hint 2

`intro` the claim, apply it to `0`, and look at the equality you get.

### Hint 3

`cases` on that equality. `1 = 0` has no constructor.

## inc_dec_id

### Hint 1

Predict the term `step (step n .inc) .dec` reduces to, before choosing a tactic.

### Hint 2

Increment is `n + 1`. Decrement of a successor is definitional. This one does not need `Nat.add_zero`.

### Hint 3

`rfl`.

# assessment01

## applyTwice

### Hint 1

"Twice" is two uses of `f`, not a recursive search.

### Hint 2

The result of the inner call is the argument of the outer call.

### Hint 3

The body is `f` applied to `f a`.

## xor_exclusive

### Hint 1

`b` is a `Bool`. One split sees both rows of the truth table you care about.

### Hint 2

`!b` computes once the constructor is known.

### Hint 3

Split the Boolean, then check whether both sides compute to the same value in each branch.

## not_true_and_false

### Hint 1

Assume `True ∧ False`. You only need the half that is impossible.

### Hint 2

`And.right` of the assumption has type `False`.

### Hint 3

`intro h`, then `exact` the right projection. `False` is the goal's contradiction; `exact` of a `False` proof needs `False.elim` only if the goal is not itself `False`. Here the goal is `¬ _`, so after `intro` the goal is `False`.

## toggle_toggle

### Hint 1

`rfl` cannot see through `toggle` until `d` is a constructor.

### Hint 2

`cases d` makes two goals. Each one computes.

### Hint 3

After splitting the door, try reflexivity on each branch.

## toggle_not_id

### Hint 1

The guarded fact `toggle .closed == .open` says closed is not a fixed point.

### Hint 2

Assume the universal claim and apply it to `.closed`.

### Hint 3

`cases` the resulting equation `.open = .closed`.

## late_penalty_not_strict

### Hint 1

Read the guard `penalty true 0 == 0` again. Saturation is the crack in the spec.

### Hint 2

Specialize the claimed universal at `0`.

### Hint 3

The equality becomes `1 = 0`. `cases` closes a proof of the negation.

## penalty_after_add_zero

### Hint 1

`penalty false` returns its grade unchanged. Which argument does addition inspect in `g + 0`?

### Hint 2

`calc` through `g + 0`, then use the lemma from Lesson 3.

### Hint 3

The two sides already compute to the same term. Which tactic checks that?

## add_is_not_mul

### Hint 1

Pick small numerals. You need a pair where sum and product differ.

### Hint 2

`1` and `1` is enough. Check the two guards already in the file.

### Hint 3

`intro` the claim, apply it to `1` and `1`, and `cases` the equality.
