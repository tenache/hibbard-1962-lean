module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hibbard's 1962 theorems on binary search trees

Thomas N. Hibbard, *Some combinatorial properties of certain trees with
applications to searching and sorting*, Journal of the ACM 9 (1962), 13-28.

The paper computes the mean search length in the binary search tree of a random
sequence (Theorem 1) and gives the deletion algorithm now called Hibbard deletion.
It proves that deleting a random element from such a tree leaves the mean search
lengths of the tree of a random sequence of one element fewer (Theorem 2); its
proof shows the same for the distribution of the tree shape. It also analyses the
path inspected by a deletion and a minimal-storage sorting algorithm.

Theorem 2 is about one deletion. Section 2.1.3 of the paper further asserts that
the formulas persist under random insertions and deletions in any order. That
assertion is not formalised here: it fails for keys in random relative order
(Knott 1975; Jonassen and Knuth 1978).

A random sequence is formalised by summing over all orderings of a finite set
`S`. The paper's `n` is the number of elements of `S`.
-/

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

/-! ## The results -/

/-- **Theorem 1, equation (1).** The mean open search length in the tree of a
random sequence of `n` distinct terms is `2 (1/2 + 1/3 + ⋯ + 1/(n+1))`. -/
theorem theorem1_open (S : Finset α) :
    meanOpen S = 2 * ∑ k ∈ Finset.Icc 2 (S.card + 1), (1 / k : ℚ) := by
  sorry

/-- **Theorem 1, equation (2).** `l̄'(n) = ((n + 1) / n) l̄(n) - 1`. -/
theorem theorem1_internal (S : Finset α) (hS : S.Nonempty) :
    meanInternal S = (S.card + 1) / S.card * meanOpen S - 1 := by
  sorry

/-- **Equation (3).** `2 log ((n+2)/2) < l̄(n) < 2 log (n+1)`, natural logarithms. -/
theorem meanOpen_bounds (S : Finset α) (hS : S.Nonempty) :
    2 * Real.log ((S.card + 2) / 2) < (meanOpen S : ℝ) ∧
      (meanOpen S : ℝ) < 2 * Real.log (S.card + 1) := by
  sorry

/-- **Equation (4).** The mean length of the path inspected by a random deletion
is `l̄(n) + (1/n) (1/2 + 1/3 + ⋯ + 1/n - 1 + 2/(n+1))`. -/
theorem meanDeletionPath_eq (S : Finset α) (hS : S.Nonempty) :
    meanDeletionPath S =
      meanOpen S + 1 / S.card *
        (∑ k ∈ Finset.Icc 2 S.card, (1 / k : ℚ) - 1 + 2 / (S.card + 1)) := by
  sorry

/-- The tree obtained by deleting `y` from the sequence search tree of `R` is the
sequence search tree of `d(R, y)`. -/
theorem delete_seqTree (R : List α) (hR : R.Nodup) (y : α) (hy : y ∈ R) :
    (seqTree R).delete y = seqTree (deleteSeq R y) := by
  sorry

/-- **The counting step in the proof of Theorem 2.** If `|S| = n + 1`, every
ordering `Q` of the ranks `0, …, n - 1` is the sequence of ranks of `d(R, y)` for
exactly `(n + 1) ^ 2` pairs `(R, y)`. -/
theorem card_deleteSeq_eq (S : Finset α) (n : ℕ) (hS : S.card = n + 1)
    (Q : List ℕ) (hQ : Q.Perm (List.range n)) :
    ((orderings S).map fun R => (S.filter fun y => ranks (deleteSeq R y) = Q).card).sum =
      (n + 1) ^ 2 := by
  sorry

open Classical in
/-- **Theorem 2, distributional form: a random deletion leaves a random tree.**
Let `|S| = n + 1` and `|S'| = n`. Every tree shape arises from exactly
`(n + 1) ^ 2` times as many pairs (ordering `R` of `S`, deleted element `y`) as
orderings of `S'`. The paper states only the two consequences (5) and (6) below as
Theorem 2; this form is implicit in its proof. -/
theorem theorem2_shape {β : Type*} [LinearOrder β] (S : Finset α) (S' : Finset β)
    (h : S.card = S'.card + 1) (t : Tree Unit) :
    ((orderings S).map fun R =>
        (S.filter fun y => ((seqTree R).delete y).shape = t).card).sum =
      S.card ^ 2 * (orderings S').countP fun R => (seqTree R).shape = t := by
  sorry

/-- **Theorem 2, equation (5).** The mean open search length after a random
deletion from `n` elements is the mean open search length for `n - 1`. -/
theorem theorem2_open {β : Type*} [LinearOrder β] (S : Finset α) (S' : Finset β)
    (h : S.card = S'.card + 1) : meanOpenAfterDeletion S = meanOpen S' := by
  sorry

/-- **Theorem 2, equation (6).** The mean internal search length after a random
deletion from `n` elements is the mean internal search length for `n - 1`. For
`n = 1` there are no internal paths left; both sides are then `0` by Lean's
convention `x / 0 = 0`, and the paper's formula is undefined. -/
theorem theorem2_internal {β : Type*} [LinearOrder β] (S : Finset α) (S' : Finset β)
    (h : S.card = S'.card + 1) : meanInternalAfterDeletion S = meanInternal S' := by
  sorry

/-- **Equation (7).** The mean number of comparisons made by the sorting
algorithm on a random ordering of `n` distinct terms is `n l̄'(n) - n`. For
`n = 0` both sides are `0`, using Lean's convention `x / 0 = 0` in `meanInternal`. -/
theorem mean_comparisons (S : Finset α) :
    (((orderings S).map comparisons).sum : ℕ) / (S.card ! : ℚ) =
      S.card * meanInternal S - S.card := by
  sorry

/-- **Worst case of the sorting algorithm (Section 2.2).** Sorting `n` distinct
terms takes at most `n (n - 1) / 2` comparisons. -/
theorem comparisons_le (R : List α) : comparisons R ≤ R.length * (R.length - 1) / 2 := by
  sorry

/-- The worst case occurs for an ascending or a descending sequence. -/
theorem comparisons_of_sorted (R : List α)
    (hR : R.Pairwise (· < ·) ∨ R.Pairwise (· > ·)) :
    comparisons R = R.length * (R.length - 1) / 2 := by
  sorry

/-- **Auxiliary storage (Section 2.2).** Sorting the shorter subsequence first
keeps the table of postponed subsequences within `log₂ n` entries. The bound holds
for every list, but `tableSize` describes the sort only for distinct terms. -/
theorem tableSize_le_log (R : List α) : tableSize R ≤ Nat.log 2 R.length := by
  sorry

end Hibbard1962
