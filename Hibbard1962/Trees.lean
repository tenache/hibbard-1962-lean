module

public import Hibbard1962.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Trees, insertion at the end of a sequence, and deletion -/

@[expose] public section

namespace Hibbard1962

namespace Tree

variable {α β γ : Type*}

/-- The number of proper nodes. -/
def size : Tree α → ℕ
  | nil => 0
  | node l _ r => size l + size r + 1

@[simp] theorem size_map (f : α → β) (t : Tree α) : (t.map f).size = t.size := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [map, size, hl, hr]

@[simp] theorem size_shape (t : Tree α) : t.shape.size = t.size := size_map _ _

theorem map_map (f : α → β) (g : β → γ) (t : Tree α) : (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [map, hl, hr]

@[simp] theorem shape_map (f : α → β) (t : Tree α) : (t.map f).shape = t.shape := by
  simp only [shape, map_map]
  try rfl

@[simp] theorem openLengths_map (f : α → β) (t : Tree α) :
    (t.map f).openLengths = t.openLengths := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [map, openLengths, hl, hr]

@[simp] theorem internalLengths_map (f : α → β) (t : Tree α) :
    (t.map f).internalLengths = t.internalLengths := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [map, internalLengths, hl, hr]

@[simp] theorem leftLength_map (f : α → β) (t : Tree α) :
    (t.map f).leftLength = t.leftLength := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [map, leftLength, hl]

@[simp] theorem openSum_shape (t : Tree α) : t.shape.openSum = t.openSum := by
  simp [openSum, shape]

@[simp] theorem internalSum_shape (t : Tree α) : t.shape.internalSum = t.internalSum := by
  simp [internalSum, shape]

@[simp] theorem leftLength_shape (t : Tree α) : t.shape.leftLength = t.leftLength := by
  simp [shape]

theorem sum_map_succ (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem length_openLengths (t : Tree α) : t.openLengths.length = t.size + 1 := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [openLengths, size, hl, hr]; omega

theorem length_internalLengths (t : Tree α) : t.internalLengths.length = t.size := by
  induction t with
  | nil => rfl
  | node l x r hl hr => simp [internalLengths, size, hl, hr]

@[simp] theorem openSum_nil : (nil : Tree α).openSum = 0 := rfl

theorem openSum_node (l : Tree α) (x : α) (r : Tree α) :
    (node l x r).openSum = l.openSum + r.openSum + (l.size + r.size + 2) := by
  simp only [openSum, openLengths, sum_map_succ, List.sum_append, List.length_append,
    length_openLengths]; omega

@[simp] theorem internalSum_nil : (nil : Tree α).internalSum = 0 := rfl

theorem internalSum_node (l : Tree α) (x : α) (r : Tree α) :
    (node l x r).internalSum = l.internalSum + r.internalSum + (l.size + r.size + 1) := by
  simp only [internalSum, internalLengths, List.sum_cons, sum_map_succ, List.sum_append,
    List.length_append, length_internalLengths]; omega

/-- `l'(T) = l(T) - n`. -/
theorem openSum_eq (t : Tree α) : t.openSum = t.internalSum + t.size := by
  induction t with
  | nil => rfl
  | node l x r hl hr => rw [openSum_node, internalSum_node, hl, hr, size]; omega

/-- Put a new leaf at the `k`-th blank node, counted from the left. -/
def insAt : Tree Unit → ℕ → Tree Unit
  | nil, _ => node nil () nil
  | node l x r, k =>
    if k ≤ l.size then node (insAt l k) x r else node l x (insAt r (k - l.size - 1))

theorem size_insAt (t : Tree Unit) (k : ℕ) : (insAt t k).size = t.size + 1 := by
  induction t generalizing k with
  | nil => rfl
  | node l x r hl hr => rw [insAt]; split <;> simp only [size, hl, hr] <;> omega

theorem sum_insAt_node (l r : Tree Unit) (x : Unit) (f : Tree Unit → ℕ) :
    ∑ k ∈ Finset.range ((node l x r).size + 1), f (insAt (node l x r) k) =
      ∑ k ∈ Finset.range (l.size + 1), f (node (insAt l k) x r) +
        ∑ k ∈ Finset.range (r.size + 1), f (node l x (insAt r k)) := by
  rw [show (node l x r).size + 1 = (l.size + 1) + (r.size + 1) by simp only [size]; omega,
    Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [insAt, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [insAt, ite_eq_right (by omega), show l.size + 1 + k - l.size - 1 = k by omega]

theorem sum_openSum_insAt (t : Tree Unit) :
    ∑ k ∈ Finset.range (t.size + 1), (insAt t k).openSum =
      (t.size + 2) * t.openSum + 2 * (t.size + 1) := by
  induction t with
  | nil => simp [insAt, size, openSum_node]
  | node l x r hl hr =>
    rw [sum_insAt_node]
    simp only [openSum_node, size_insAt, Finset.sum_add_distrib, hl, hr, Finset.sum_const,
      Finset.card_range, smul_eq_mul, size]
    ring

theorem sum_leftLength_insAt (t : Tree Unit) :
    ∑ k ∈ Finset.range (t.size + 1), (insAt t k).leftLength =
      (t.size + 1) * t.leftLength + 1 := by
  induction t with
  | nil => simp [insAt, size, leftLength]
  | node l x r hl hr =>
    rw [sum_insAt_node]
    simp only [leftLength, Finset.sum_add_distrib, hl, Finset.sum_const,
      Finset.card_range, smul_eq_mul, size]
    ring

end Tree

open Hibbard1962.Tree

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

@[simp] theorem seqTree_nil : seqTree ([] : List α) = .nil := by rw [seqTree]

theorem seqTree_cons (x : α) (xs : List α) :
    seqTree (x :: xs) =
      .node (seqTree (xs.filter fun z => z < x)) x (seqTree (xs.filter fun z => x < z)) := by
  rw [seqTree]

/-- Induction along the recursion of `seqTree`. -/
theorem seq_induction {P : List α → Prop} (nil : P [])
    (cons : ∀ x xs, P (xs.filter fun z => z < x) → P (xs.filter fun z => x < z) → P (x :: xs))
    (R : List α) : P R := by
  induction h : R.length using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    cases R with
    | nil => exact nil
    | cons x xs =>
      simp only [List.length_cons] at h
      exact cons x xs
        (ih _ (by have := List.length_filter_le (fun z => decide (z < x)) xs; omega) _ rfl)
        (ih _ (by have := List.length_filter_le (fun z => decide (x < z)) xs; omega) _ rfl)

theorem length_filter_lt_add_gt (x : α) (xs : List α) (h : x ∉ xs) :
    (xs.filter fun z => z < x).length + (xs.filter fun z => x < z).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    rcases lt_or_gt_of_ne h.1 with h1 | h1 <;>
      simp only [List.filter_cons, h1, not_lt_of_gt h1, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons] <;> omega

theorem size_seqTree (R : List α) (hR : R.Nodup) : (seqTree R).size = R.length := by
  induction R using seq_induction with
  | nil => simp [size]
  | cons x xs h1 h2 =>
    rw [List.nodup_cons] at hR
    rw [seqTree_cons, size, h1 (hR.2.filter _), h2 (hR.2.filter _), List.length_cons,
      length_filter_lt_add_gt x xs hR.1]

/-- A strictly monotone relabelling of the sequence relabels the tree. -/
theorem seqTree_map (g : α → β) (R : List α)
    (hg : ∀ a ∈ R, ∀ b ∈ R, (g a < g b ↔ a < b)) :
    seqTree (R.map g) = (seqTree R).map g := by
  induction R using seq_induction with
  | nil => simp [Tree.map]
  | cons x xs h1 h2 =>
    have e1 : (xs.map g).filter (fun z => z < g x) = (xs.filter fun z => z < x).map g := by
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun a ha => ?_)
      simp [hg a (by simp [ha]) x (by simp)]
    have e2 : (xs.map g).filter (fun z => g x < z) = (xs.filter fun z => x < z).map g := by
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun a ha => ?_)
      simp [hg x (by simp) a (by simp [ha])]
    have s1 : ∀ p : α → Bool, ∀ a ∈ xs.filter p, ∀ b ∈ xs.filter p, (g a < g b ↔ a < b) :=
      fun p a ha b hb => hg a (List.mem_cons_of_mem _ (List.mem_of_mem_filter ha)) b
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hb))
    rw [List.map_cons, seqTree_cons, e1, e2, h1 (s1 _), h2 (s1 _), seqTree_cons, Tree.map]

/-- Adding a new last term puts a new leaf at the blank node given by its rank. -/
theorem shape_seqTree_append (R : List α) (y : α) (hR : R.Nodup) (hy : y ∉ R) :
    (seqTree (R ++ [y])).shape =
      insAt (seqTree R).shape (R.filter fun z => z < y).length := by
  induction R using seq_induction with
  | nil => simp [seqTree_cons, shape, Tree.map, insAt]
  | cons x xs h1 h2 =>
    rw [List.nodup_cons] at hR
    simp only [List.mem_cons, not_or] at hy
    have hs := size_seqTree _ (hR.2.filter fun z => decide (z < x))
    have hx := length_filter_lt_add_gt x xs hR.1
    rw [List.cons_append, seqTree_cons, seqTree_cons]
    rcases lt_or_gt_of_ne hy.1 with h | h
    · have e1 : (xs ++ [y]).filter (fun z => z < x) = (xs.filter fun z => z < x) ++ [y] := by
        simp [List.filter_append, h]
      have e2 : (xs ++ [y]).filter (fun z => x < z) = xs.filter fun z => x < z := by
        simp [List.filter_append, not_lt_of_gt h]
      have e3 : (xs.filter fun z => z < x).filter (fun z => z < y) =
          xs.filter fun z => z < y := by
        rw [List.filter_filter]
        refine List.filter_congr fun a _ => ?_
        by_cases ha : a < y
        · simp [ha, ha.trans h]
        · simp [ha]
      have h1' := h1 (hR.2.filter _) (fun hm => hy.2 (List.mem_of_mem_filter hm))
      rw [e3] at h1'
      have hle : (xs.filter fun z => z < y).length ≤ (xs.filter fun z => z < x).length := by
        rw [← e3]; exact List.length_filter_le _ _
      have e4 : (x :: xs).filter (fun z => z < y) = xs.filter fun z => z < y := by
        simp [List.filter_cons, not_lt_of_gt h]
      rw [e1, e2, e4]
      simp only [shape, Tree.map] at h1' ⊢
      rw [insAt, ite_eq_left (by rw [size_map, hs]; exact hle), h1']
    · have e1 : (xs ++ [y]).filter (fun z => z < x) = xs.filter fun z => z < x := by
        simp [List.filter_append, not_lt_of_gt h]
      have e2 : (xs ++ [y]).filter (fun z => x < z) = (xs.filter fun z => x < z) ++ [y] := by
        simp [List.filter_append, h]
      have h2' := h2 (hR.2.filter _) (fun hm => hy.2 (List.mem_of_mem_filter hm))
      have e4 : ((x :: xs).filter fun z => z < y).length =
          (xs.filter fun z => z < x).length + 1 +
            ((xs.filter fun z => x < z).filter fun z => z < y).length := by
        have hn := length_filter_lt_add_gt x (xs.filter fun z => z < y)
          (fun hm => hR.1 (List.mem_of_mem_filter hm))
        have e5 : (xs.filter fun z => z < y).filter (fun z => z < x) =
            xs.filter fun z => z < x := by
          rw [List.filter_filter]
          refine List.filter_congr fun a _ => ?_
          by_cases ha : a < x
          · simp [ha, ha.trans h]
          · simp [ha]
        have e6 : (xs.filter fun z => z < y).filter (fun z => x < z) =
            (xs.filter fun z => x < z).filter fun z => z < y := by
          rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr fun a _ => Bool.and_comm _ _
        rw [e5, e6] at hn
        rw [List.filter_cons, ite_eq_left (by simpa using h), List.length_cons]
        omega
      rw [e1, e2, e4]
      simp only [shape, Tree.map] at h2' ⊢
      rw [insAt, ite_eq_right (by rw [size_map, hs]; omega), h2', size_map, hs]
      congr 2
      omega

/-! ### Deletion -/

theorem removeMin_seqTree (R : List α) (hR : R.Nodup) (m : α) (hm : R.min? = some m) :
    (seqTree R).removeMin = some (m, seqTree (R.erase m)) := by
  induction R using seq_induction with
  | nil => simp at hm
  | cons x xs h1 _ =>
    rw [List.nodup_cons] at hR
    obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.1 hm
    rw [seqTree_cons, removeMin]
    rcases List.mem_cons.1 hmem with rfl | hmx
    · have e : xs.filter (fun z => z < m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using hmin a (List.mem_cons_of_mem _ ha)
      have e2 : xs.filter (fun z => m < z) = xs := by
        rw [List.filter_eq_self]
        intro a ha
        simpa using lt_of_le_of_ne (hmin a (List.mem_cons_of_mem _ ha))
          (fun h => hR.1 (h ▸ ha))
      rw [e, e2, seqTree_nil, removeMin, List.erase_cons_head]
    · have hlt : m < x := lt_of_le_of_ne (hmin x (by simp)) (fun h => hR.1 (h ▸ hmx))
      have hm' : (xs.filter fun z => z < x).min? = some m := by
        rw [List.min?_eq_some_iff]
        exact ⟨List.mem_filter.2 ⟨hmx, by simpa using hlt⟩,
          fun b hb => hmin b (List.mem_cons_of_mem _ (List.mem_of_mem_filter hb))⟩
      rw [h1 (hR.2.filter _) hm', List.erase_cons_tail (by simpa using hlt.ne'), seqTree_cons]
      simp only
      rw [hR.2.erase_eq_filter, List.filter_filter, List.filter_filter,
        (hR.2.filter _).erase_eq_filter, List.filter_filter]
      congr 4
      · exact List.filter_congr fun a _ => Bool.and_comm _ _
      · refine List.filter_congr fun a _ => ?_
        by_cases ha : x < a
        · simp [ha, (hlt.trans ha).ne']
        · simp [ha]

/-- `deleteSeq` written as a recursion, when the next larger term is `s`. -/
def deleteAux (s y : α) : List α → List α
  | [] => []
  | a :: P => if a = y then s :: P.erase s else if a = s then s :: P.erase y
      else a :: deleteAux s y P

theorem deleteSeq_none (P : List α) (y : α) (h : (P.filter fun z => y < z).min? = none) :
    deleteSeq P y = P.erase y := by
  simp only [deleteSeq, h]

theorem map_if_eq_self (P : List α) (y s : α) (h : y ∉ P) :
    P.map (fun w => if w = y then s else w) = P := by
  conv_rhs => rw [← List.map_id P]
  exact List.map_congr_left fun a ha => ite_eq_right fun (e : a = y) => h (e ▸ ha)

theorem deleteSeq_some (P : List α) (y s : α) (hP : P.Nodup) (hys : y ≠ s)
    (hy : y ∈ P) (h : (P.filter fun z => y < z).min? = some s) :
    deleteSeq P y = deleteAux s y P := by
  have key : ∀ P : List α, P.Nodup → y ∈ P →
      (if P.idxOf s < P.idxOf y then P.erase y
        else (P.erase s).map fun w => if w = y then s else w) = deleteAux s y P := by
    intro P
    induction P with
    | nil => intro _ h; simp at h
    | cons a P ih =>
      intro hP hy
      rw [List.nodup_cons] at hP
      rw [deleteAux]
      by_cases hay : a = y
      · subst hay
        rw [ite_eq_left rfl, List.idxOf_cons_self, ite_eq_right (Nat.not_lt_zero _),
          List.erase_cons_tail (by simpa using hys), List.map_cons, ite_eq_left rfl,
          map_if_eq_self _ _ _ fun hm => hP.1 (List.mem_of_mem_erase hm)]
      · have hyP : y ∈ P := (List.mem_cons.1 hy).resolve_left (Ne.symm hay)
        rw [ite_eq_right hay]
        by_cases has : a = s
        · subst has
          rw [ite_eq_left rfl, List.idxOf_cons_self, List.idxOf_cons_ne _ hay,
            ite_eq_left (Nat.succ_pos _), List.erase_cons_tail (by simpa using hay)]
        · rw [ite_eq_right has, ← ih hP.2 hyP, List.idxOf_cons_ne _ hay, List.idxOf_cons_ne _ has]
          simp only [Nat.succ_lt_succ_iff]
          rw [List.erase_cons_tail (by simpa using hay),
            List.erase_cons_tail (by simpa using has), List.map_cons, ite_eq_right hay]
          split <;> rfl
  rw [deleteSeq, h]
  exact key P hP hy

theorem filter_deleteAux_of_not (p : α → Bool) (s y : α) (P : List α) (hs : p s = false)
    (hy : p y = false) : (deleteAux s y P).filter p = P.filter p := by
  have he : ∀ (P : List α) (b : α), p b = false → (P.erase b).filter p = P.filter p := by
    intro P b hb
    induction P with
    | nil => rfl
    | cons a P ih =>
      by_cases hab : a = b
      · subst hab; simp [hb]
      · rw [List.erase_cons_tail (by simpa using hab), List.filter_cons, List.filter_cons, ih]
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [deleteAux]
    split
    · next h => subst h; simp [hs, hy, he]
    · split
      · next h => subst h; simp [hs, he _ _ hy]
      · simp only [List.filter_cons, ih]

theorem filter_deleteAux_of (p : α → Bool) (s y : α) (P : List α) (hs : p s = true)
    (hy : p y = true) : (deleteAux s y P).filter p = deleteAux s y (P.filter p) := by
  have he : ∀ (P : List α) (b : α), p b = true → (P.erase b).filter p = (P.filter p).erase b := by
    intro P b hb
    induction P with
    | nil => rfl
    | cons a P ih =>
      by_cases hab : a = b
      · subst hab; simp [hb]
      · rw [List.erase_cons_tail (by simpa using hab), List.filter_cons, List.filter_cons, ih]
        split
        · rw [List.erase_cons_tail (by simpa using hab)]
        · rfl
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [deleteAux]
    split
    · next h => subst h; simp [hs, hy, he, deleteAux]
    · next h1 =>
      split
      · next h => subst h; simp [hs, he _ _ hy, deleteAux, h1]
      · next h2 =>
        simp only [List.filter_cons, ih]
        split
        · rw [deleteAux, ite_eq_right h1, ite_eq_right h2]
        · rfl

theorem min?_filter_eq_none {P : List α} {y : α} :
    (P.filter fun z => y < z).min? = none ↔ ∀ z ∈ P, z ≤ y := by
  rw [List.min?_eq_none_iff, List.filter_eq_nil_iff]
  simp

theorem min?_filter_eq_some {P : List α} {y s : α} :
    (P.filter fun z => y < z).min? = some s ↔ s ∈ P ∧ y < s ∧ ∀ z ∈ P, y < z → s ≤ z := by
  rw [List.min?_eq_some_iff]
  simp [List.mem_filter, and_assoc]

theorem delete_seqTree_aux (R : List α) (hR : R.Nodup) (y : α) (hy : y ∈ R) :
    (seqTree R).delete y = seqTree (deleteSeq R y) := by
  induction R using seq_induction with
  | nil => simp at hy
  | cons x xs h1 h2 =>
    have hR' := hR
    rw [List.nodup_cons] at hR
    rw [seqTree_cons, Tree.delete]
    rcases lt_trichotomy y x with h | h | h
    · -- `y` is in the left subtree
      have hyx : y ∈ xs := (List.mem_cons.1 hy).resolve_left h.ne
      have hyl : y ∈ xs.filter fun z => z < x := List.mem_filter.2 ⟨hyx, by simpa using h⟩
      rw [ite_eq_left h, h1 (hR.2.filter _) hyl]
      obtain ⟨s, hs⟩ : ∃ s, ((x :: xs).filter fun z => y < z).min? = some s := by
        cases hc : ((x :: xs).filter fun z => y < z).min? with
        | none => exact absurd (min?_filter_eq_none.1 hc x (by simp)) (not_le_of_gt h)
        | some s => exact ⟨s, rfl⟩
      obtain ⟨hsm, hys, hsmin⟩ := min?_filter_eq_some.1 hs
      rw [deleteSeq_some _ _ _ hR' hys.ne hy hs, deleteAux, ite_eq_right h.ne']
      by_cases hxs : x = s
      · subst hxs
        rw [ite_eq_left rfl, seqTree_cons]
        have hn : ((xs.filter fun z => z < x).filter fun z => y < z).min? = none := by
          rw [min?_filter_eq_none]
          intro z hz
          have hz' := List.mem_filter.1 hz
          by_contra hc
          exact absurd (hsmin z (List.mem_cons_of_mem _ hz'.1) (not_le.1 hc))
            (not_le_of_gt (by simpa using hz'.2))
        rw [deleteSeq_none _ _ hn, hR.2.erase_eq_filter, (hR.2.filter _).erase_eq_filter,
          List.filter_filter, List.filter_filter, List.filter_filter]
        congr 2
        · exact List.filter_congr fun a _ => Bool.and_comm _ _
        · refine List.filter_congr fun a _ => ?_
          by_cases ha : x < a
          · simp [ha, (h.trans ha).ne']
          · simp [ha]
      · have hsx : s < x := lt_of_le_of_ne (hsmin x (by simp) h) (Ne.symm hxs)
        have hsm' : s ∈ xs := (List.mem_cons.1 hsm).resolve_left (Ne.symm hxs)
        have hs' : ((xs.filter fun z => z < x).filter fun z => y < z).min? = some s := by
          rw [min?_filter_eq_some]
          exact ⟨List.mem_filter.2 ⟨hsm', by simpa using hsx⟩, hys, fun z hz hyz =>
            hsmin z (List.mem_cons_of_mem _ (List.mem_of_mem_filter hz)) hyz⟩
        rw [ite_eq_right hxs, seqTree_cons, deleteSeq_some _ _ _ (hR.2.filter _) hys.ne hyl hs',
          filter_deleteAux_of _ _ _ _ (by simpa using hsx) (by simpa using h),
          filter_deleteAux_of_not _ _ _ _ (by simpa using hsx.le) (by simpa using h.le)]
    · -- `y` is the root
      subst h
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      cases hc : ((y :: xs).filter fun z => y < z).min? with
      | none =>
        have hle := min?_filter_eq_none.1 hc
        have e : xs.filter (fun z => y < z) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          simpa using hle a (List.mem_cons_of_mem _ ha)
        have e2 : xs.filter (fun z => z < y) = xs := by
          rw [List.filter_eq_self]
          intro a ha
          simpa using lt_of_le_of_ne (hle a (List.mem_cons_of_mem _ ha)) fun h => hR.1 (h ▸ ha)
        rw [deleteSeq_none _ _ hc, List.erase_cons_head, e, e2, seqTree_nil, removeMin]
      | some s =>
        obtain ⟨hsm, hys, hsmin⟩ := min?_filter_eq_some.1 hc
        have hsm' : s ∈ xs := (List.mem_cons.1 hsm).resolve_left hys.ne'
        have hc' : (xs.filter fun z => y < z).min? = some s :=
          min?_filter_eq_some.2 ⟨hsm', hys, fun z hz => hsmin z (List.mem_cons_of_mem _ hz)⟩
        rw [deleteSeq_some _ _ _ hR' hys.ne hy hc, deleteAux, ite_eq_left rfl, seqTree_cons,
          removeMin_seqTree _ (hR.2.filter _) s hc']
        simp only
        rw [hR.2.erase_eq_filter, (hR.2.filter _).erase_eq_filter,
          List.filter_filter, List.filter_filter, List.filter_filter]
        congr 2
        · refine List.filter_congr fun a ha => ?_
          rcases lt_trichotomy a y with h | h | h
          · simp [h, h.trans hys, (h.trans hys).ne]
          · exact absurd (h ▸ ha) hR.1
          · simp [not_lt_of_gt h, not_lt_of_ge (hsmin a (List.mem_cons_of_mem _ ha) h)]
        · refine List.filter_congr fun a ha => ?_
          by_cases h : y < a
          · have := hsmin a (List.mem_cons_of_mem _ ha) h
            by_cases has : a = s
            · subst has; simp
            · simp [h, has, lt_of_le_of_ne this (Ne.symm has)]
          · have : ¬ s < a := fun hsa => h (hys.trans hsa)
            simp [h, this]
    · -- `y` is in the right subtree
      have hyx : y ∈ xs := (List.mem_cons.1 hy).resolve_left h.ne'
      have hyr : y ∈ xs.filter fun z => x < z := List.mem_filter.2 ⟨hyx, by simpa using h⟩
      rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, h2 (hR.2.filter _) hyr]
      cases hc : ((x :: xs).filter fun z => y < z).min? with
      | none =>
        have hle := min?_filter_eq_none.1 hc
        have hn : ((xs.filter fun z => x < z).filter fun z => y < z).min? = none :=
          min?_filter_eq_none.2 fun z hz =>
            hle z (List.mem_cons_of_mem _ (List.mem_of_mem_filter hz))
        rw [deleteSeq_none _ _ hc, deleteSeq_none _ _ hn,
          List.erase_cons_tail (by simpa using h.ne), seqTree_cons, hR.2.erase_eq_filter,
          (hR.2.filter _).erase_eq_filter, List.filter_filter, List.filter_filter,
          List.filter_filter]
        congr 2
        · refine List.filter_congr fun a _ => ?_
          by_cases ha : a < x
          · simp [ha, (ha.trans h).ne]
          · simp [ha]
        · exact List.filter_congr fun a _ => Bool.and_comm _ _
      | some s =>
        obtain ⟨hsm, hys, hsmin⟩ := min?_filter_eq_some.1 hc
        have hxs : x < s := h.trans hys
        have hsm' : s ∈ xs := (List.mem_cons.1 hsm).resolve_left hxs.ne'
        have hs' : ((xs.filter fun z => x < z).filter fun z => y < z).min? = some s := by
          rw [min?_filter_eq_some]
          exact ⟨List.mem_filter.2 ⟨hsm', by simpa using hxs⟩, hys, fun z hz hyz =>
            hsmin z (List.mem_cons_of_mem _ (List.mem_of_mem_filter hz)) hyz⟩
        rw [deleteSeq_some _ _ _ hR' hys.ne hy hc, deleteAux, ite_eq_right h.ne, ite_eq_right hxs.ne,
          seqTree_cons, deleteSeq_some _ _ _ (hR.2.filter _) hys.ne hyr hs',
          filter_deleteAux_of_not _ _ _ _ (by simpa using hxs.le) (by simpa using h.le),
          filter_deleteAux_of _ _ _ _ (by simpa using hxs) (by simpa using h)]

/-- `deleteSeq` commutes with strictly monotone relabelling. -/
theorem deleteSeq_map (g : α → β) (P : List α) (y : α) (hP : P.Nodup) (hy : y ∈ P)
    (hg : ∀ a ∈ P, ∀ b ∈ P, (g a < g b ↔ a < b)) :
    deleteSeq (P.map g) (g y) = (deleteSeq P y).map g := by
  have hinj : ∀ a ∈ P, ∀ b ∈ P, g a = g b → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab ((hg a ha b hb).2 h).ne
    · exact h
    · exact absurd hab.symm ((hg b hb a ha).2 h).ne
  have hPm : (P.map g).Nodup := (List.nodup_map_iff_inj_on hP).2 hinj
  have herase : ∀ (Q : List α), Q ⊆ P → ∀ b ∈ P, (Q.map g).erase (g b) = (Q.erase b).map g := by
    intro Q hQ b hb
    induction Q with
    | nil => rfl
    | cons a Q ih =>
      have ha : a ∈ P := hQ (by simp)
      by_cases hab : a = b
      · subst hab; simp
      · rw [List.map_cons, List.erase_cons_tail (by simpa using fun e => hab (hinj a ha b hb e)),
          List.erase_cons_tail (by simpa using hab), List.map_cons,
          ih fun z hz => hQ (List.mem_cons_of_mem _ hz)]
  cases hc : (P.filter fun z => y < z).min? with
  | none =>
    have hn : ((P.map g).filter fun z => g y < z).min? = none := by
      rw [min?_filter_eq_none] at hc ⊢
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact not_lt.1 fun hlt => absurd ((hg y hy a ha).1 hlt) (not_lt_of_ge (hc a ha))
    rw [deleteSeq_none _ _ hc, deleteSeq_none _ _ hn, herase P (List.Subset.refl _) y hy]
  | some s =>
    obtain ⟨hsm, hys, hsmin⟩ := min?_filter_eq_some.1 hc
    have hlt : g y < g s := (hg y hy s hsm).2 hys
    have hs' : ((P.map g).filter fun z => g y < z).min? = some (g s) := by
      rw [min?_filter_eq_some]
      refine ⟨List.mem_map_of_mem hsm, hlt, fun z hz hyz => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact not_lt.1 fun h => absurd ((hg a ha s hsm).1 h)
        (not_lt_of_ge (hsmin a ha ((hg y hy a ha).1 hyz)))
    rw [deleteSeq_some _ _ _ hP hys.ne hy hc,
      deleteSeq_some _ _ _ hPm hlt.ne (List.mem_map_of_mem hy) hs']
    have : ∀ Q : List α, Q ⊆ P → deleteAux (g s) (g y) (Q.map g) = (deleteAux s y Q).map g := by
      intro Q hQ
      induction Q with
      | nil => rfl
      | cons a Q ih =>
        have ha : a ∈ P := hQ (by simp)
        have hQ' : Q ⊆ P := fun z hz => hQ (List.mem_cons_of_mem _ hz)
        rw [List.map_cons, deleteAux, deleteAux]
        by_cases h1 : a = y
        · rw [ite_eq_left h1, ite_eq_left (congrArg g h1), herase Q hQ' s hsm, List.map_cons]
        · rw [ite_eq_right h1, ite_eq_right fun e => h1 (hinj a ha y hy e)]
          by_cases h2 : a = s
          · rw [ite_eq_left h2, ite_eq_left (congrArg g h2), herase Q hQ' y hy, List.map_cons]
          · rw [ite_eq_right h2, ite_eq_right fun e => h2 (hinj a ha s hsm e), ih hQ', List.map_cons]
    exact this P (List.Subset.refl _)

theorem deleteSeq_subset (P : List α) (y : α) : deleteSeq P y ⊆ P := by
  intro z hz
  rw [deleteSeq] at hz
  split at hz
  · exact List.mem_of_mem_erase hz
  · next s hs =>
    split at hz
    · exact List.mem_of_mem_erase hz
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      split
      · exact (min?_filter_eq_some.1 hs).1
      · exact List.mem_of_mem_erase hw

/-! ### Comparisons and the auxiliary table -/

theorem comparisons_eq (R : List α) (hR : R.Nodup) :
    comparisons R + R.length = (seqTree R).internalSum := by
  induction R using seq_induction with
  | nil => simp [comparisons]
  | cons x xs h1 h2 =>
    rw [List.nodup_cons] at hR
    rw [comparisons, seqTree_cons, internalSum_node, ← h1 (hR.2.filter _), ← h2 (hR.2.filter _),
      size_seqTree _ (hR.2.filter _), size_seqTree _ (hR.2.filter _), List.length_cons]
    have := length_filter_lt_add_gt x xs hR.1
    omega

theorem length_filter_lt_add_gt_le (x : α) (xs : List α) :
    (xs.filter fun z => z < x).length + (xs.filter fun z => x < z).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rcases lt_trichotomy a x with h | h | h
    · simp only [List.filter_cons, h, not_lt_of_gt h, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons]; omega
    · subst h; simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true,
        ite_false, List.length_cons]; omega
    · simp only [List.filter_cons, h, not_lt_of_gt h, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons]; omega

theorem comparisons_le_aux (R : List α) :
    2 * comparisons R ≤ R.length * (R.length - 1) := by
  induction R using seq_induction with
  | nil => simp [comparisons]
  | cons x xs h1 h2 =>
    have hs := length_filter_lt_add_gt_le x xs
    have hm : ∀ a m : ℕ, a ≤ m → a * (a - 1) ≤ a * (m - 1) := fun a m h =>
      Nat.mul_le_mul_left _ (by omega)
    have k1 := h1.trans (hm _ xs.length (by omega))
    have k2 := h2.trans (hm _ xs.length (by omega))
    have k3 := Nat.mul_le_mul_right (xs.length - 1) hs
    rw [Nat.add_mul] at k3
    rw [comparisons, List.length_cons, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos xs.length with h0 | h0
    · rw [h0] at k1 k2 k3 ⊢; omega
    · obtain ⟨m, hm'⟩ : ∃ m, xs.length = m + 1 := ⟨xs.length - 1, by omega⟩
      rw [hm'] at k1 k2 k3 ⊢
      simp only [Nat.add_sub_cancel] at k1 k2 k3
      nlinarith

theorem comparisons_sorted_aux (R : List α)
    (hR : R.Pairwise (· < ·) ∨ R.Pairwise (· > ·)) :
    2 * comparisons R = R.length * (R.length - 1) := by
  induction R with
  | nil => simp [comparisons]
  | cons x xs ih =>
    have hstep : comparisons (x :: xs) = xs.length + comparisons xs := by
      rw [comparisons]
      rcases hR with h | h <;> rw [List.pairwise_cons] at h
      · rw [List.filter_eq_nil_iff.2 fun a ha => by simpa using (h.1 a ha).le,
          List.filter_eq_self.2 fun a ha => by simpa using h.1 a ha]
        simp [comparisons]
      · rw [List.filter_eq_self.2 fun a ha => by simpa using h.1 a ha,
          List.filter_eq_nil_iff.2 fun a ha => by simpa using (h.1 a ha).le]
        simp [comparisons]
    have hx := ih (hR.imp (fun h => (List.pairwise_cons.1 h).2) fun h => (List.pairwise_cons.1 h).2)
    rw [hstep, Nat.mul_add, hx, List.length_cons, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos xs.length with h0 | h0
    · rw [h0]
    · obtain ⟨m, hm⟩ : ∃ m, xs.length = m + 1 := ⟨xs.length - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]; ring

theorem tableSize_le_log_aux (R : List α) : tableSize R ≤ Nat.log 2 R.length := by
  induction R using seq_induction with
  | nil => simp [tableSize]
  | cons x xs h1 h2 =>
    rw [tableSize]
    split
    · exact Nat.zero_le _
    · next hne =>
      have hpos : 0 < xs.length := List.length_pos_iff.2 hne
      have hsum := length_filter_lt_add_gt_le x xs
      have hstep : ∀ m, 2 * m ≤ xs.length → Nat.log 2 m + 1 ≤ Nat.log 2 (xs.length + 1) := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [Nat.log_zero_right]
          exact Nat.log_pos (by norm_num) (by omega)
        · rw [← Nat.log_mul_base (by norm_num) hm0.ne']
          exact Nat.log_mono_right (by omega)
      rw [List.length_cons]
      dsimp only
      split
      · exact max_le ((Nat.succ_le_succ h1).trans (hstep _ (by omega)))
          (h2.trans (Nat.log_mono_right (by omega)))
      · exact max_le ((Nat.succ_le_succ h2).trans (hstep _ (by omega)))
          (h1.trans (Nat.log_mono_right (by omega)))

end Hibbard1962
