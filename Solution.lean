module

public import Hibbard1962.Averages

/-! # The theorems of `Challenge.lean`, proved -/

public section

namespace Hibbard1962

open Nat Tree

variable {α : Type*} [LinearOrder α]

/-- **Theorem 1, equation (1).** The mean open search length in the tree of a
random sequence of `n` distinct terms is `2 (1/2 + 1/3 + ⋯ + 1/(n+1))`. -/
theorem theorem1_open (S : Finset α) :
    meanOpen S = 2 * ∑ k ∈ Finset.Icc 2 (S.card + 1), (1 / k : ℚ) := by
  rw [meanOpen_eq, V_closed, mul_div_cancel_left₀]
  exact_mod_cast (Nat.factorial_pos _).ne'

/-- **Theorem 1, equation (2).** `l̄'(n) = ((n + 1) / n) l̄(n) - 1`. -/
theorem theorem1_internal (S : Finset α) (hS : S.Nonempty) :
    meanInternal S = (S.card + 1) / S.card * meanOpen S - 1 := by
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hf : (S.card ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn1 : (S.card : ℚ) + 1 ≠ 0 := by positivity
  rw [meanInternal_eq, meanOpen_eq, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Equation (3).** `2 log ((n+2)/2) < l̄(n) < 2 log (n+1)`, natural logarithms. -/
theorem meanOpen_bounds (S : Finset α) (hS : S.Nonempty) :
    2 * Real.log ((S.card + 2) / 2) < (meanOpen S : ℝ) ∧
      (meanOpen S : ℝ) < 2 * Real.log (S.card + 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hS.card_pos.ne'
  have h := harmonic_bounds m
  rw [theorem1_open, hm]
  push_cast at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Equation (4) in terms of `l̄(n)` and the harmonic number. -/
theorem meanDeletionPath_eq_aux (S : Finset α) (hS : S.Nonempty) :
    meanDeletionPath S =
      meanOpen S + 1 / S.card * (meanOpen S - ∑ k ∈ Finset.Icc 1 S.card, (1 / k : ℚ)) := by
  have hn : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hf : (S.card ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn1 : (S.card : ℚ) + 1 ≠ 0 := by positivity
  have h : (((orderings S).map fun R => ∑ y ∈ S, (seqTree R).deletionPathLength y).sum : ℚ) +
      V₀ S.card = V S.card := by exact_mod_cast sum_deletionPath_orderings S
  rw [V₀_closed] at h
  rw [meanDeletionPath, eq_sub_of_add_eq h, meanOpen_eq, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Equation (4).** The mean length of the path inspected by a random deletion
is `l̄(n) + (1/n) (1/2 + 1/3 + ⋯ + 1/n - 1 + 2/(n+1))`. -/
theorem meanDeletionPath_eq (S : Finset α) (hS : S.Nonempty) :
    meanDeletionPath S =
      meanOpen S + 1 / S.card *
        (∑ k ∈ Finset.Icc 2 S.card, (1 / k : ℚ) - 1 + 2 / (S.card + 1)) := by
  have hpos : 1 ≤ S.card := hS.card_pos
  have h1 : ∑ k ∈ Finset.Icc 1 S.card, (1 / k : ℚ) =
      1 + ∑ k ∈ Finset.Icc 2 S.card, (1 / k : ℚ) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hpos]
    norm_num
    rfl
  rw [meanDeletionPath_eq_aux S hS, h1, theorem1_open,
    Finset.sum_Icc_succ_top (by omega : 2 ≤ S.card + 1)]
  push_cast
  ring

/-- The tree obtained by deleting `y` from the sequence search tree of `R` is the
sequence search tree of `d(R, y)`. -/
theorem delete_seqTree (R : List α) (hR : R.Nodup) (y : α) (hy : y ∈ R) :
    (seqTree R).delete y = seqTree (deleteSeq R y) := by
  exact delete_seqTree_aux R hR y hy

/-- **The counting step in the proof of Theorem 2.** If `|S| = n + 1`, every
ordering `Q` of the ranks `0, …, n - 1` is the sequence of ranks of `d(R, y)` for
exactly `(n + 1) ^ 2` pairs `(R, y)`. -/
theorem card_deleteSeq_eq (S : Finset α) (n : ℕ) (hS : S.card = n + 1)
    (Q : List ℕ) (hQ : Q.Perm (List.range n)) :
    ((orderings S).map fun R => (S.filter fun y => ranks (deleteSeq R y) = Q).card).sum =
      (n + 1) ^ 2 := by
  have h := sum_deleteSeq_orderings S n hS (fun P => if ranks P = Q then 1 else 0)
    (fun R => if ranks R = Q then 1 else 0)
    (fun y P _ => by rw [ranks_map _ _ fun a _ b _ => up_lt_up y a b])
    (fun R hR => by rw [ranks_map _ _ fun a ha b hb => rk_lt_rk S (hR a ha) (hR b hb)])
  simp only [Finset.card_filter]
  rw [h, ← countP_eq_sum]
  have hc : (List.permutations' (List.range n)).countP (fun P => ranks P = Q) =
      (List.permutations' (List.range n)).count Q := by
    refine List.countP_congr fun P hP => ?_
    rw [ranks_perm_range n P (List.mem_permutations'.1 hP)]
    simp
  have hnd : (List.permutations' (List.range n)).Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.1
      (List.nodup_permutations _ List.nodup_range)
  rw [hc, List.count_eq_one_of_mem hnd (List.mem_permutations'.2 hQ), Nat.mul_one]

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
  have h1 := sum_delete_orderings S S'.card h fun u => if u = t then 1 else 0
  have h2 := sum_shape_orderings S' fun u => if u = t then 1 else 0
  simp only [Finset.card_filter]
  rw [h1, ← h2, h, ← countP_eq_sum]

/-- **Theorem 2, equation (5).** The mean open search length after a random
deletion from `n` elements is the mean open search length for `n - 1`. -/
theorem theorem2_open {β : Type*} [LinearOrder β] (S : Finset α) (S' : Finset β)
    (h : S.card = S'.card + 1) : meanOpenAfterDeletion S = meanOpen S' := by
  have h1 := sum_delete_orderings S S'.card h openSum
  simp only [openSum_shape] at h1
  have h2 : ((List.permutations' (List.range S'.card)).map fun P => (seqTree P).openSum).sum =
      V S'.card := by simp [V]
  have hf : (S'.card ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn1 : (S'.card : ℚ) + 1 ≠ 0 := by positivity
  rw [meanOpenAfterDeletion, h1, h2, meanOpen_eq, h, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Theorem 2, equation (6).** The mean internal search length after a random
deletion from `n` elements is the mean internal search length for `n - 1`. For
`n = 1` there are no internal paths left; both sides are then `0` by Lean's
convention `x / 0 = 0`, and the paper's formula is undefined. -/
theorem theorem2_internal {β : Type*} [LinearOrder β] (S : Finset α) (S' : Finset β)
    (h : S.card = S'.card + 1) : meanInternalAfterDeletion S = meanInternal S' := by
  have h1 := sum_delete_orderings S S'.card h internalSum
  have h2 := sum_shape_orderings S' internalSum
  simp only [internalSum_shape] at h1 h2
  have hf : (S'.card ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn1 : (S'.card : ℚ) + 1 ≠ 0 := by positivity
  rw [meanInternalAfterDeletion, h1, ← h2, meanInternal, h, Nat.factorial_succ]
  push_cast
  rw [add_sub_cancel_right]
  rcases eq_or_ne (S'.card : ℚ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **Equation (7).** The mean number of comparisons made by the sorting
algorithm on a random ordering of `n` distinct terms is `n l̄'(n) - n`. For
`n = 0` both sides are `0`, using Lean's convention `x / 0 = 0` in `meanInternal`. -/
theorem mean_comparisons (S : Finset α) :
    (((orderings S).map comparisons).sum : ℕ) / (S.card ! : ℚ) =
      S.card * meanInternal S - S.card := by
  have hf : (S.card ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h : (((orderings S).map comparisons).sum : ℚ) + S.card * S.card ! =
      ((orderings S).map fun R => (seqTree R).internalSum).sum := by
    have : ((orderings S).map comparisons).sum + S.card * S.card ! =
        ((orderings S).map fun R => (seqTree R).internalSum).sum := by
      rw [Nat.mul_comm, ← length_orderings, ← sum_map_const', ← sum_map_add']
      refine sum_map_congr fun R hR => ?_
      rw [← comparisons_eq R (nodup_of_mem_orderings hR),
        (perm_of_mem_orderings hR).length_eq, Finset.length_toList]
    exact_mod_cast this
  rw [meanInternal, ← h]
  rcases eq_or_ne (S.card : ℚ) 0 with h0 | h0
  · have hS : S = ∅ := by
      rw [← Finset.card_eq_zero]; exact_mod_cast h0
    subst hS
    simp [orderings, comparisons]
  · field_simp
    ring

/-- **Worst case of the sorting algorithm (Section 2.2).** Sorting `n` distinct
terms takes at most `n (n - 1) / 2` comparisons. -/
theorem comparisons_le (R : List α) : comparisons R ≤ R.length * (R.length - 1) / 2 := by
  have h := comparisons_le_aux R
  omega

/-- The worst case occurs for an ascending or a descending sequence. -/
theorem comparisons_of_sorted (R : List α)
    (hR : R.Pairwise (· < ·) ∨ R.Pairwise (· > ·)) :
    comparisons R = R.length * (R.length - 1) / 2 := by
  have h := comparisons_sorted_aux R hR
  omega

/-- **Auxiliary storage (Section 2.2).** Sorting the shorter subsequence first
keeps the table of postponed subsequences within `log₂ n` entries. The bound holds
for every list, but `tableSize` describes the sort only for distinct terms. -/
theorem tableSize_le_log (R : List α) : tableSize R ≤ Nat.log 2 R.length := by
  exact tableSize_le_log_aux R

end Hibbard1962
