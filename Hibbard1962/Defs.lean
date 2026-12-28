module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Cast.Order.Field

/-! # Definitions, identical to those in `Challenge.lean` -/

@[expose] public section

namespace Hibbard1962

open Nat

/-! ## Trees and the paths in them (Section 1.1) -/

/-- A binary search tree in the sense of the paper: every proper node carries a
label and has exactly one left and one right link; `nil` is a blank node. -/
inductive Tree (α : Type*) where
  /-- A blank node. -/
  | nil : Tree α
  /-- A proper node with its left subtree, its label and its right subtree. -/
  | node (left : Tree α) (label : α) (right : Tree α) : Tree α

namespace Tree

variable {α β : Type*}

/-- Relabel the proper nodes of a tree. -/
def map (f : α → β) : Tree α → Tree β
  | nil => nil
  | node l x r => node (map f l) (f x) (map f r)

/-- The shape of a tree: the tree with its labels forgotten. -/
def shape (t : Tree α) : Tree Unit := t.map fun _ => ()

/-- The lengths of the open search paths, i.e. the paths from the root to each
blank node. The length of a path is the number of proper nodes in it. -/
def openLengths : Tree α → List ℕ
  | nil => [0]
  | node l _ r => (openLengths l ++ openLengths r).map (· + 1)

/-- The lengths of the internal search paths, i.e. the paths from the root to
each proper node. -/
def internalLengths : Tree α → List ℕ
  | nil => []
  | node l _ r => 1 :: (internalLengths l ++ internalLengths r).map (· + 1)

/-- `l(T)`: the sum of the lengths of all open search paths. -/
def openSum (t : Tree α) : ℕ := t.openLengths.sum

/-- `l'(T)`: the sum of the lengths of all internal search paths. -/
def internalSum (t : Tree α) : ℕ := t.internalLengths.sum

/-- The length of the open search path that uses left links only. -/
def leftLength : Tree α → ℕ
  | nil => 0
  | node l _ _ => leftLength l + 1

/-- Remove the node with the smallest label (the leftmost proper node), putting
its right subtree in its place. Returns the label and the remaining tree, or
`none` for the empty tree. -/
def removeMin : Tree α → Option (α × Tree α)
  | nil => none
  | node l x r =>
    match removeMin l with
    | none => some (x, r)
    | some (m, l') => some (m, node l' x r)

variable [LinearOrder α]

/-- Hibbard's deletion `D(T, S, y)` (Section 1.3). Find the node labelled `y`.
(i) If its right subtree is empty, replace the node by its left subtree.
(ii) Otherwise replace its label by the smallest label of the right subtree, and
replace the node that held that label by its own right subtree. -/
def delete : Tree α → α → Tree α
  | nil, _ => nil
  | node l x r, y =>
    if y < x then node (delete l y) x r
    else if x < y then node l x (delete r y)
    else
      match removeMin r with
      | none => l
      | some (m, r') => node l m r'

/-- The length of the path `t` inspected when `y` is deleted: from the root to
the node labelled `y`, then right, then along left links to a blank node. -/
def deletionPathLength : Tree α → α → ℕ
  | nil, _ => 0
  | node l x r, y =>
    if y < x then deletionPathLength l y + 1
    else if x < y then deletionPathLength r y + 1
    else leftLength r + 1

end Tree

variable {α : Type*} [LinearOrder α]

/-! ## Sequence search trees and averages (Section 1.2) -/

/-- The sequence search tree of a sequence `R`: the first term is the root, the
smaller terms form the left subtree and the larger terms the right subtree, in
each case keeping their order in `R`. -/
def seqTree : List α → Tree α
  | [] => .nil
  | x :: xs =>
    .node (seqTree (xs.filter fun z => z < x)) x (seqTree (xs.filter fun z => x < z))
termination_by R => R.length
decreasing_by
  all_goals
    rw [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

/-- The `n!` orderings of the elements of a finite set `S`. -/
noncomputable def orderings (S : Finset α) : List (List α) := S.toList.permutations

/-- `l̄(n)`: the mean length of an open search path, over all orderings of `S`
and all `n + 1` open paths of each tree, where `n = |S|`. -/
noncomputable def meanOpen (S : Finset α) : ℚ :=
  (((orderings S).map fun R => (seqTree R).openSum).sum : ℕ) / ((S.card + 1)! : ℚ)

/-- `l̄'(n)`: the mean length of an internal search path, over all orderings of
`S` and all `n` proper nodes of each tree, where `n = |S|`. -/
noncomputable def meanInternal (S : Finset α) : ℚ :=
  (((orderings S).map fun R => (seqTree R).internalSum).sum : ℕ) / (S.card * S.card ! : ℚ)

/-! ## Averages after a random deletion (Section 1.3) -/

/-- The mean open search length after deleting a random element of `S` from the
tree of a random ordering of `S`: there are `n * n!` trees with `n` open paths. -/
noncomputable def meanOpenAfterDeletion (S : Finset α) : ℚ :=
  (((orderings S).map fun R => ∑ y ∈ S, ((seqTree R).delete y).openSum).sum : ℕ) /
    (S.card * (S.card * S.card !) : ℚ)

/-- The mean internal search length after deleting a random element of `S` from
the tree of a random ordering of `S`: there are `n * n!` trees with `n - 1`
proper nodes. -/
noncomputable def meanInternalAfterDeletion (S : Finset α) : ℚ :=
  (((orderings S).map fun R => ∑ y ∈ S, ((seqTree R).delete y).internalSum).sum : ℕ) /
    ((S.card - 1) * (S.card * S.card !) : ℚ)

/-- `l̄_d(n)`: the mean length of the path inspected by a random deletion. -/
noncomputable def meanDeletionPath (S : Finset α) : ℚ :=
  (((orderings S).map fun R => ∑ y ∈ S, (seqTree R).deletionPathLength y).sum : ℕ) /
    (S.card * S.card ! : ℚ)

/-- The sequence `d(P, y)` in the proof of Theorem 2. Let `s` be the smallest
term of `P` greater than `y`. If there is none, or `s` comes before `y`, remove
`y` from `P`. Otherwise remove `s` and put it in the place of `y`. -/
def deleteSeq (P : List α) (y : α) : List α :=
  match (P.filter fun z => y < z).min? with
  | none => P.erase y
  | some s =>
    if P.idxOf s < P.idxOf y then P.erase y
    else (P.erase s).map fun w => if w = y then s else w

/-- The sequence of ranks `r(R)`, counted from `0`: each term is replaced by the
number of smaller terms. -/
def ranks (R : List α) : List ℕ := R.map fun x => (R.filter fun z => z < x).length

/-! ## The sorting algorithm (Section 2.2) -/

/-- The number of comparisons made by the sorting algorithm on a sequence of
distinct terms: the first term is compared with every other term, then the
smaller and the larger terms are sorted separately. -/
def comparisons : List α → ℕ
  | [] => 0
  | x :: xs =>
    xs.length + comparisons (xs.filter fun z => z < x) +
      comparisons (xs.filter fun z => x < z)
termination_by R => R.length
decreasing_by
  all_goals
    rw [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

/-- The number of entries needed in the table of postponed subsequences.
Sequences of length at most one need none. Otherwise the longer of the two
subsequences is entered in the table while the shorter one is sorted, and it is
removed again before being sorted itself. -/
def tableSize : List α → ℕ
  | [] => 0
  | x :: xs =>
    let a := xs.filter fun z => z < x
    let b := xs.filter fun z => x < z
    if xs = [] then 0
    else if a.length < b.length then max (tableSize a + 1) (tableSize b)
    else max (tableSize b + 1) (tableSize a)
termination_by R => R.length
decreasing_by
  all_goals
    rw [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

end Hibbard1962
