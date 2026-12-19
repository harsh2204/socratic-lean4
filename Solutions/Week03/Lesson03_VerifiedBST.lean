/-
Lesson 03 — A verified binary search tree
MiniVM will look up names in an ordered tree. Ordering has to be a property of
the *whole* subtree (`AllLT` / `AllGT`), not just the two children of the root.
The second version typechecks, and it is wrong.

Socratic prompts:

1. Predict. `insert` on a leaf, then `contains` of that same key. What is the `Bool`?
2. Spot the flaw. `bad` below is "locally ordered": every parent is on the correct
   side of its child. `contains bad 6` is `false`. Where did the search go?
3. Counterexample. Which conjunct of `BST bad` actually fails?
-/

namespace MiniVM.BST

inductive Tree where
  | leaf
  | node (left : Tree) (key : Nat) (right : Tree)
  deriving Repr, DecidableEq

/-- Every key in the tree is strictly below `bound`. -/
def AllLT (bound : Nat) : Tree → Prop
  | .leaf => True
  | .node l k r => k < bound ∧ AllLT bound l ∧ AllLT bound r

/-- Every key in the tree is strictly above `bound`. -/
def AllGT (bound : Nat) : Tree → Prop
  | .leaf => True
  | .node l k r => bound < k ∧ AllGT bound l ∧ AllGT bound r

def BST : Tree → Prop
  | .leaf => True
  | .node l k r => BST l ∧ BST r ∧ AllLT k l ∧ AllGT k r

def insert : Tree → Nat → Tree
  | .leaf, x => .node .leaf x .leaf
  | .node l k r, x =>
    if x < k then .node (insert l x) k r
    else if k < x then .node l k (insert r x)
    else .node l k r

def contains : Tree → Nat → Bool
  | .leaf, _ => false
  | .node l k r, x =>
    if x < k then contains l x
    else if k < x then contains r x
    else true

def memTree : Tree → Nat → Bool
  | .leaf, _ => false
  | .node l k r, x => x == k || memTree l x || memTree r x

theorem allLT_insert {ub x : Nat} (t : Tree) (hx : x < ub) (h : AllLT ub t) :
    AllLT ub (insert t x) := by
  induction t with
  | leaf =>
    unfold insert AllLT
    exact ⟨hx, trivial, trivial⟩
  | node l k r ihL ihR =>
    rcases h with ⟨hk, hl, hr⟩
    unfold insert
    split
    · unfold AllLT
      exact ⟨hk, ihL hl, hr⟩
    · split
      · unfold AllLT
        exact ⟨hk, hl, ihR hr⟩
      · unfold AllLT
        exact ⟨hk, hl, hr⟩

theorem allGT_insert {lb x : Nat} (t : Tree) (hx : lb < x) (h : AllGT lb t) :
    AllGT lb (insert t x) := by
  induction t with
  | leaf =>
    unfold insert AllGT
    exact ⟨hx, trivial, trivial⟩
  | node l k r ihL ihR =>
    rcases h with ⟨hk, hl, hr⟩
    unfold insert
    split
    · unfold AllGT
      exact ⟨hk, ihL hl, hr⟩
    · split
      · unfold AllGT
        exact ⟨hk, hl, ihR hr⟩
      · unfold AllGT
        exact ⟨hk, hl, hr⟩

theorem bst_insert (t : Tree) (x : Nat) (h : BST t) : BST (insert t x) := by
  induction t with
  | leaf =>
    unfold insert BST AllLT AllGT
    exact ⟨trivial, trivial, trivial, trivial⟩
  | node l k r ihL ihR =>
    rcases h with ⟨hlB, hrB, hlt, hgt⟩
    unfold insert
    split
    · rename_i hxk
      unfold BST
      exact ⟨ihL hlB, hrB, allLT_insert l hxk hlt, hgt⟩
    · split
      · rename_i _ hxk
        unfold BST
        exact ⟨hlB, ihR hrB, hlt, allGT_insert r hxk hgt⟩
      · unfold BST
        exact ⟨hlB, hrB, hlt, hgt⟩

theorem contains_insert (t : Tree) (x : Nat) : contains (insert t x) x = true := by
  induction t with
  | leaf =>
    unfold insert contains
    have hxx : ¬ x < x := Nat.lt_irrefl x
    rw [ite_eq_right hxx, ite_eq_right hxx]
  | node l k r ihL ihR =>
    unfold insert
    split
    · rename_i hxk
      unfold contains
      split
      · exact ihL
      · rename_i hnot
        exact absurd hxk hnot
    · split
      · rename_i hnot _hgt
        unfold contains
        split
        · rename_i hxk
          exact absurd hxk hnot
        · exact ihR
      · rename_i hnot _hngt
        unfold contains
        split
        · rename_i hxk
          exact absurd hxk hnot
        · rfl

/-! ## The broken invariant: parent/child only -/

/-- Only the root's immediate children are checked. Grandchildren can cross the root. -/
def immediateLT : Tree → Nat → Bool
  | .leaf, _ => true
  | .node _ x _, k => decide (x < k)

def immediateGT : Tree → Nat → Bool
  | .leaf, _ => true
  | .node _ x _, k => decide (k < x)

def LocalOrdered : Tree → Bool
  | .leaf => true
  | .node l k r => LocalOrdered l && LocalOrdered r && immediateLT l k && immediateGT r k

/--
```
      5
     / \
    3   7
     \
      6
```
`6` sits in the left subtree of `5`, so a BST search for `6` walks right and misses it.
-/
def bad : Tree :=
  .node (.node .leaf 3 (.node .leaf 6 .leaf)) 5 (.node .leaf 7 .leaf)

theorem not_bst_bad : ¬ BST bad := by
  intro h
  simp [bad, BST, AllLT] at h

#guard LocalOrdered bad == true
#guard memTree bad 6 == true
#guard contains bad 6 == false

def sample : Tree :=
  insert (insert (insert .leaf 2) 1) 3

#guard contains sample 1 && contains sample 2 && contains sample 3
#guard contains sample 4 == false

end MiniVM.BST
