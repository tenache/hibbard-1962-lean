module

public import Hibbard1962.Counting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Closed forms -/

@[expose] public section

namespace Hibbard1962

open Nat Hibbard1962.Tree

theorem V_closed (n : ℕ) :
    (V n : ℚ) = ((n + 1)! : ℚ) * (2 * ∑ k ∈ Finset.Icc 2 (n + 1), (1 / k : ℚ)) := by
  induction n with
  | zero => simp [V, List.permutations', openSum, shape, Tree.map, openLengths]
  | succ n ih =>
    rw [V_succ, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1 + 1), Nat.factorial_succ (n + 1)]
    push_cast
    rw [ih]
    have : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem V₀_closed (n : ℕ) :
    (V₀ n : ℚ) = (n ! : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 / k : ℚ) := by
  induction n with
  | zero => simp [V₀, List.permutations', shape, Tree.map, leftLength]
  | succ n ih =>
    rw [V₀_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.factorial_succ]
    push_cast
    rw [ih]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

section

variable {α : Type*} [LinearOrder α]

theorem sum_openSum (S : Finset α) :
    ((orderings S).map fun R => (seqTree R).openSum).sum = V S.card := by
  rw [V, ← sum_shape_orderings S openSum]
  simp only [openSum_shape]

theorem length_orderings (S : Finset α) : (orderings S).length = S.card ! := by
  rw [orderings, List.length_permutations, Finset.length_toList]

theorem sum_internalSum (S : Finset α) :
    ((orderings S).map fun R => (seqTree R).internalSum).sum + S.card * S.card ! =
      V S.card := by
  rw [← sum_openSum, Nat.mul_comm, ← length_orderings, ← sum_map_const', ← sum_map_add']
  refine sum_map_congr fun R hR => ?_
  rw [openSum_eq, size_seqTree R (nodup_of_mem_orderings hR),
    (perm_of_mem_orderings hR).length_eq, Finset.length_toList]

theorem meanOpen_eq (S : Finset α) : meanOpen S = V S.card / ((S.card + 1)! : ℚ) := by
  rw [meanOpen, sum_openSum]

theorem meanInternal_eq (S : Finset α) :
    meanInternal S = (V S.card - S.card * S.card ! : ℚ) / (S.card * S.card ! : ℚ) := by
  have h : (((orderings S).map fun R => (seqTree R).internalSum).sum : ℚ) +
      S.card * S.card ! = V S.card := by exact_mod_cast sum_internalSum S
  rw [meanInternal, ← h, add_sub_cancel_right]

end

/-- `log (a + 1) - log a` lies strictly between `1 / (a + 1)` and `1 / a`. -/
theorem log_step (a : ℝ) (ha : 0 < a) :
    1 / (a + 1) < Real.log (a + 1) - Real.log a ∧ Real.log (a + 1) - Real.log a < 1 / a := by
  constructor
  · have h := Real.log_lt_sub_one_of_pos (x := a / (a + 1)) (by positivity)
      (by rw [Ne, div_eq_one_iff_eq (by positivity)]; linarith)
    rw [Real.log_div ha.ne' (by positivity)] at h
    have e : a / (a + 1) - 1 = -(1 / (a + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_lt_sub_one_of_pos (x := (a + 1) / a) (by positivity)
      (by rw [Ne, div_eq_one_iff_eq ha.ne']; linarith)
    rw [Real.log_div (by positivity) ha.ne'] at h
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith

theorem harmonic_bounds (n : ℕ) :
    Real.log (((n + 1 : ℕ) + 2 : ℝ) / 2) < ∑ k ∈ Finset.Icc 2 (n + 1 + 1), (1 / k : ℝ) ∧
      ∑ k ∈ Finset.Icc 2 (n + 1 + 1), (1 / k : ℝ) < Real.log ((n + 1 : ℕ) + 1 : ℝ) := by
  induction n with
  | zero =>
    have h1 := (log_step 2 (by norm_num)).2
    have h2 := (log_step 1 (by norm_num)).1
    have e : Real.log ((((0 + 1 : ℕ) : ℝ) + 2) / 2) = Real.log (2 + 1) - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    constructor
    · rw [e]; simpa using h1
    · simp only [Real.log_one, sub_zero] at h2; norm_num at h2 ⊢; exact h2
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1 + 1 + 1)]
    have h1 := (log_step ((n : ℝ) + 3) (by positivity)).2
    have h2 := (log_step ((n : ℝ) + 2) (by positivity)).1
    obtain ⟨i1, i2⟩ := ih
    rw [Real.log_div (by positivity) (by norm_num)] at i1 ⊢
    push_cast at i1 i2 ⊢
    have a1 : (n : ℝ) + 1 + 2 = n + 3 := by ring
    have a2 : (n : ℝ) + 1 + 1 + 2 = n + 3 + 1 := by ring
    have a3 : (n : ℝ) + 1 + 1 = n + 2 := by ring
    have a4 : (n : ℝ) + 2 + 1 = n + 3 := by ring
    rw [a1] at i1
    rw [a3] at i2
    rw [a2]
    simp only [a3, a4] at *
    constructor <;> linarith

end Hibbard1962
