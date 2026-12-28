module

public import Hibbard1962.Trees
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Sums over all orderings -/

@[expose] public section

namespace Hibbard1962

open Nat Hibbard1962.Tree List

/-! ### Sums over lists -/

theorem sum_map_add' {ι : Type*} (l : List ι) (f g : ι → ℕ) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [map_cons, sum_cons, ih]; omega

theorem sum_map_mul' {ι : Type*} (l : List ι) (c : ℕ) (f : ι → ℕ) :
    (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [map_cons, sum_cons, ih, Nat.mul_add]

theorem sum_map_const' {ι : Type*} (l : List ι) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [map_cons, sum_cons, ih, length_cons]; ring

theorem sum_map_congr {ι : Type*} {l : List ι} {f g : ι → ℕ} (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum := by
  rw [map_congr_left h]

theorem sum_map_flatMap {ι κ : Type*} (l : List ι) (f : ι → List κ) (g : κ → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [flatMap_cons, map_append, sum_append, map_cons, sum_cons, ih]

theorem sum_map_finset {ι κ : Type*} (l : List ι) (s : Finset κ) (f : ι → κ → ℕ) :
    (l.map fun i => ∑ k ∈ s, f i k).sum = ∑ k ∈ s, (l.map fun i => f i k).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [map_cons, sum_cons, ih, Finset.sum_add_distrib]

theorem sum_map_perm {ι : Type*} {l l' : List ι} (h : l ~ l') (f : ι → ℕ) :
    (l.map f).sum = (l'.map f).sum := (h.map f).sum_eq

theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [range_succ, map_append, sum_append, ih, Finset.sum_range_succ]; simp

theorem countP_eq_sum {ι : Type*} (l : List ι) (p : ι → Prop) [DecidablePred p] :
    l.countP (fun i => p i) = (l.map fun i => if p i then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [countP_cons, map_cons, sum_cons, ih]
    by_cases h : p a <;> simp [h, Nat.add_comm]

/-! ### Inserting `y` everywhere -/

section Insert

variable {α : Type*} [LinearOrder α]

theorem erase_of_mem_aux (y : α) (M P : List α) (hy : y ∉ M) (hP : P ∈ permutations'Aux y M) :
    P.erase y = M := by
  induction M generalizing P with
  | nil => simp only [permutations'Aux, mem_singleton] at hP; subst hP; simp
  | cons a M ih =>
    simp only [mem_cons, not_or] at hy
    simp only [permutations'Aux, mem_cons, mem_map] at hP
    rcases hP with rfl | ⟨P', hP', rfl⟩
    · simp
    · rw [erase_cons_tail (by simpa using Ne.symm hy.1), ih P' hy.2 hP']

theorem length_aux (y : α) (M : List α) : (permutations'Aux y M).length = M.length + 1 := by
  induction M with
  | nil => rfl
  | cons a M ih => simp only [permutations'Aux, length_cons, length_map, ih]

/-- The local count behind Theorem 2. Insert `s` and then `y` in all possible
ways into `L`; then `d(-, y)` produces the insertion of `s` at position `i`
exactly `2 (|L| + 1 - i)` times. -/
theorem sum_deleteAux (s y : α) (hys : y ≠ s) (L : List α) (hs : s ∉ L) (hy : y ∉ L)
    (F : List α → ℕ) :
    ((permutations'Aux s L).map fun Q =>
        ((permutations'Aux y Q).map fun P => F (deleteAux s y P)).sum).sum =
      ((permutations'Aux s L).map fun Q => 2 * (Q.length - Q.idxOf s) * F Q).sum := by
  induction L generalizing F with
  | nil => simp [permutations'Aux, deleteAux, hys.symm]; ring
  | cons a L ih =>
    simp only [mem_cons, not_or] at hs hy
    have h1 : ((permutations'Aux y (a :: L)).map fun P => F (deleteAux s y (s :: P))).sum =
        (L.length + 2) * F (s :: a :: L) := by
      rw [sum_map_congr (g := fun _ => F (s :: a :: L)), sum_map_const', length_aux, length_cons]
      intro P hP
      rw [deleteAux, ite_eq_right hys.symm, ite_eq_left rfl,
        erase_of_mem_aux y (a :: L) P (by simp [hy.1, hy.2]) hP]
    have h2 : ((permutations'Aux s L).map fun Q =>
        ((permutations'Aux y (a :: Q)).map fun P => F (deleteAux s y P)).sum).sum =
        (L.length + 1) * F (s :: a :: L) +
          ((permutations'Aux s L).map fun Q =>
            ((permutations'Aux y Q).map fun P => F (a :: deleteAux s y P)).sum).sum := by
      rw [← length_aux s L, ← sum_map_const', ← sum_map_add']
      refine sum_map_congr fun Q hQ => ?_
      rw [permutations'Aux, map_cons, sum_cons, List.map_map]
      congr 1
      · rw [deleteAux, ite_eq_left rfl, erase_cons_tail (by simpa using Ne.symm hs.1),
          erase_of_mem_aux s L Q hs.2 hQ]
      · refine sum_map_congr fun P _ => ?_
        rw [Function.comp_apply, deleteAux, ite_eq_right (Ne.symm hy.1), ite_eq_right (Ne.symm hs.1)]
    have h3 := ih hs.2 hy.2 fun Q => F (a :: Q)
    rw [show permutations'Aux s (a :: L) = (s :: a :: L) :: map (cons a) (permutations'Aux s L)
      from rfl]
    simp only [map_cons, sum_cons, List.map_map, Function.comp_def]
    rw [show permutations'Aux y (s :: a :: L) =
      (y :: s :: a :: L) :: map (cons s) (permutations'Aux y (a :: L)) from rfl]
    simp only [map_cons, sum_cons, List.map_map, Function.comp_def]
    rw [h1, h2, h3, deleteAux, ite_eq_left rfl, erase_cons_head]
    rw [sum_map_congr (l := permutations'Aux s L)
      (g := fun Q => 2 * (Q.length - Q.idxOf s) * F (a :: Q))
      (f := fun Q => 2 * ((a :: Q).length - (a :: Q).idxOf s) * F (a :: Q))]
    · simp only [length_cons, idxOf_cons_self, Nat.sub_zero]; ring
    · intro Q _
      rw [idxOf_cons_ne _ (Ne.symm hs.1), length_cons, Nat.succ_sub_succ]

theorem sum_perms_deleteAux (s y : α) (hys : y ≠ s) (M : List α) (hs : s ∉ M) (hy : y ∉ M)
    (F : List α → ℕ) :
    ((permutations' (y :: s :: M)).map fun P => F (deleteAux s y P)).sum =
      ((permutations' (s :: M)).map fun Q => 2 * (Q.length - Q.idxOf s) * F Q).sum := by
  rw [permutations', sum_map_flatMap, permutations', sum_map_flatMap, sum_map_flatMap]
  refine sum_map_congr fun L hL => ?_
  have hp := mem_permutations'.1 hL
  exact sum_deleteAux s y hys L (fun h => hs (hp.mem_iff.1 h)) (fun h => hy (hp.mem_iff.1 h)) F

theorem sum_perms_erase (y : α) (M : List α) (hy : y ∉ M) (F : List α → ℕ) :
    ((permutations' (y :: M)).map fun P => F (P.erase y)).sum =
      (M.length + 1) * ((permutations' M).map F).sum := by
  rw [permutations', sum_map_flatMap, ← sum_map_mul']
  refine sum_map_congr fun Q hQ => ?_
  have hp := mem_permutations'.1 hQ
  rw [sum_map_congr (g := fun _ => F Q), sum_map_const', length_aux, hp.length_eq]
  intro P hP
  rw [erase_of_mem_aux y Q P (fun h => hy (hp.mem_iff.1 h)) hP]

end Insert

/-! ### Orderings of `0, …, n - 1` -/

/-- The increasing map that skips the value `y`. -/
def up (y x : ℕ) : ℕ := if x < y then x else x + 1

theorem up_lt_up (y a b : ℕ) : up y a < up y b ↔ a < b := by
  unfold up; split <;> split <;> omega

theorem up_injective (y : ℕ) : Function.Injective (up y) := by
  intro a b h; unfold up at h; split at h <;> split at h <;> omega

theorem up_ne (y x : ℕ) : up y x ≠ y := by unfold up; split <;> omega

theorem up_self (y : ℕ) : up y y = y + 1 := by simp [up]

theorem range_succ_perm (n y : ℕ) (hy : y ≤ n) :
    List.range (n + 1) ~ y :: (List.range n).map (up y) := by
  refine (perm_ext_iff_of_nodup nodup_range ?_).2 fun a => ?_
  · refine nodup_cons.2 ⟨fun h => ?_, nodup_range.map (up_injective y)⟩
    obtain ⟨x, _, hx⟩ := mem_map.1 h
    exact up_ne y x hx
  · simp only [List.mem_range, mem_cons, mem_map]
    constructor
    · intro ha
      rcases lt_trichotomy a y with h | h | h
      · exact Or.inr ⟨a, by omega, by simp [up, h]⟩
      · exact Or.inl h
      · exact Or.inr ⟨a - 1, by omega, by unfold up; split <;> omega⟩
    · rintro (h | ⟨x, hx, rfl⟩)
      · omega
      · unfold up; split <;> omega

theorem sum_perms_map_up (n y : ℕ) (F : List ℕ → ℕ) :
    ((permutations' ((List.range n).map (up y))).map F).sum =
      ((permutations' (List.range n)).map fun Q => F (Q.map (up y))).sum := by
  rw [← map_permutations', List.map_map]; rfl

theorem idxOf_map_up (y x : ℕ) (Q : List ℕ) : (Q.map (up y)).idxOf (up y x) = Q.idxOf x := by
  induction Q with
  | nil => rfl
  | cons a Q ih =>
    by_cases h : a = x
    · subst h; simp
    · rw [map_cons, idxOf_cons_ne _ (fun e => h (up_injective y e)), idxOf_cons_ne _ h, ih]

theorem map_idxOf_self (Q : List ℕ) (hQ : Q.Nodup) :
    Q.map (fun x => Q.idxOf x) = List.range Q.length := by
  induction Q with
  | nil => rfl
  | cons a Q ih =>
    rw [nodup_cons] at hQ
    rw [map_cons, idxOf_cons_self, length_cons, range_succ_eq_map, ← ih hQ.2, List.map_map]
    refine congrArg _ (map_congr_left fun x hx => ?_)
    rw [Function.comp_apply, idxOf_cons_ne _ (fun e : a = x => hQ.1 (by rw [e]; exact hx))]

theorem sum_positions (n : ℕ) (Q : List ℕ) (hQ : Q ~ List.range n) :
    ∑ y ∈ Finset.range n, 2 * (n - Q.idxOf y) = n * (n + 1) := by
  have hlen : Q.length = n := by simpa using hQ.length_eq
  rw [← sum_range_list, ← sum_map_perm hQ,
    show (Q.map fun y => 2 * (n - Q.idxOf y)) =
      (Q.map fun y => Q.idxOf y).map fun i => 2 * (n - i) by rw [List.map_map]; rfl,
    map_idxOf_self Q (hQ.nodup_iff.2 nodup_range), hlen, sum_range_list, ← Finset.mul_sum]
  clear hQ hlen
  have : ∑ i ∈ Finset.range n, (n - i) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    omega
  rw [this]
  clear this
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

/-- One deleted element `y < n`. -/
theorem sum_deleteSeq_lt (n y : ℕ) (hy : y < n) (F : List ℕ → ℕ)
    (hF : ∀ Q ∈ permutations' (List.range n), F (Q.map (up y)) = F Q) :
    ((permutations' (List.range (n + 1))).map fun P => F (deleteSeq P y)).sum =
      ((permutations' (List.range n)).map fun Q => 2 * (n - Q.idxOf y) * F Q).sum := by
  set M := ((List.range n).map (up y)).erase (y + 1) with hM
  have hnd : ((List.range n).map (up y)).Nodup := nodup_range.map (up_injective y)
  have hmem : y + 1 ∈ (List.range n).map (up y) :=
    mem_map.2 ⟨y, List.mem_range.2 hy, up_self y⟩
  have hp1 : (List.range n).map (up y) ~ (y + 1) :: M := perm_cons_erase hmem
  have hp2 : List.range (n + 1) ~ y :: (y + 1) :: M :=
    (range_succ_perm n y hy.le).trans (hp1.cons y)
  have hnd2 : (y :: (y + 1) :: M).Nodup := hp2.nodup_iff.1 nodup_range
  have hsM : y + 1 ∉ M := (nodup_cons.1 (nodup_cons.1 hnd2).2).1
  have hyM : y ∉ M := fun h => (nodup_cons.1 hnd2).1 (mem_cons_of_mem _ h)
  calc _ = ((permutations' (List.range (n + 1))).map fun P => F (deleteAux (y + 1) y P)).sum := by
        refine sum_map_congr fun P hP => ?_
        have hP' := mem_permutations'.1 hP
        rw [deleteSeq_some P y (y + 1) (hP'.nodup_iff.2 nodup_range) (by omega)
          (hP'.mem_iff.2 (List.mem_range.2 (by omega)))]
        exact min?_filter_eq_some.2 ⟨hP'.mem_iff.2 (List.mem_range.2 (by omega)), by omega,
          fun z _ hz => hz⟩
    _ = ((permutations' ((y + 1) :: M)).map
          fun Q => 2 * (Q.length - Q.idxOf (y + 1)) * F Q).sum := by
        rw [sum_map_perm hp2.permutations', sum_perms_deleteAux _ _ (by omega) M hsM hyM]
    _ = _ := by
        rw [← sum_map_perm hp1.permutations', sum_perms_map_up]
        refine sum_map_congr fun Q hQ => ?_
        have hl : Q.length = n := by simpa using (mem_permutations'.1 hQ).length_eq
        rw [hF Q hQ, ← up_self y, idxOf_map_up, length_map, hl]

/-- The largest element deleted. -/
theorem sum_deleteSeq_last (n : ℕ) (F : List ℕ → ℕ)
    (hF : ∀ Q ∈ permutations' (List.range n), F (Q.map (up n)) = F Q) :
    ((permutations' (List.range (n + 1))).map fun P => F (deleteSeq P n)).sum =
      (n + 1) * ((permutations' (List.range n)).map F).sum := by
  have hnot : n ∉ (List.range n).map (up n) := fun h => by
    obtain ⟨x, _, hx⟩ := mem_map.1 h
    exact up_ne n x hx
  calc _ = ((permutations' (List.range (n + 1))).map fun P => F (P.erase n)).sum := by
        refine sum_map_congr fun P hP => ?_
        have hP' := mem_permutations'.1 hP
        rw [deleteSeq_none]
        exact min?_filter_eq_none.2 fun z hz =>
          Nat.lt_succ_iff.1 (List.mem_range.1 (hP'.mem_iff.1 hz))
    _ = _ := by
        rw [sum_map_perm (range_succ_perm n n le_rfl).permutations', sum_perms_erase n _ hnot,
          sum_perms_map_up, sum_map_congr hF]
        simp

/-- The count in the proof of Theorem 2, for any quantity that depends only on
the relative order of the terms. -/
theorem sum_deleteSeq (n : ℕ) (F : List ℕ → ℕ)
    (hF : ∀ y, ∀ Q ∈ permutations' (List.range n), F (Q.map (up y)) = F Q) :
    ((permutations' (List.range (n + 1))).map fun P =>
        ∑ y ∈ Finset.range (n + 1), F (deleteSeq P y)).sum =
      (n + 1) ^ 2 * ((permutations' (List.range n)).map F).sum := by
  rw [sum_map_finset, Finset.sum_range_succ, sum_deleteSeq_last n F (hF n),
    Finset.sum_congr rfl fun y hy => sum_deleteSeq_lt n y (Finset.mem_range.1 hy) F (hF y),
    ← sum_map_finset, sum_map_congr (g := fun Q => n * (n + 1) * F Q), sum_map_mul']
  · ring
  · intro Q hQ
    rw [← Finset.sum_mul, sum_positions n Q (mem_permutations'.1 hQ)]

/-! ### Splitting off the last term -/

theorem perms_succ_last (n : ℕ) :
    permutations' (List.range (n + 1)) ~
      (List.range (n + 1)).flatMap fun y =>
        (permutations' (List.range n)).map fun Q => Q.map (up y) ++ [y] := by
  have hnd : ∀ m, (permutations' (List.range m)).Nodup := fun m =>
    (permutations_perm_permutations' _).nodup_iff.1 (nodup_permutations _ nodup_range)
  refine (perm_ext_iff_of_nodup (hnd _) ?_).2 fun P => ?_
  · rw [nodup_flatMap]
    refine ⟨fun y _ => (hnd n).map fun Q Q' h => ?_, nodup_range.imp fun {y y'} hyy' => ?_⟩
    · exact (up_injective y).list_map (append_cancel_right h)
    · intro P hP hP'
      obtain ⟨Q, _, rfl⟩ := mem_map.1 hP
      obtain ⟨Q', _, h⟩ := mem_map.1 hP'
      exact hyy' (by simpa using (congrArg getLast? h).symm)
  · simp only [mem_permutations', mem_flatMap, mem_map]
    constructor
    · intro hP
      have hne : P ≠ [] := by
        rintro rfl
        simpa using hP.length_eq
      set y := P.getLast hne with hy
      have hPy : P.dropLast ++ [y] = P := dropLast_append_getLast hne
      have hyr : y ∈ List.range (n + 1) := hP.mem_iff.1 (getLast_mem hne)
      have hd : P.dropLast ~ (List.range n).map (up y) := by
        refine (perm_cons y).1 (Perm.trans ?_ (range_succ_perm n y ?_))
        · refine Perm.trans ?_ hP
          conv_rhs => rw [← hPy]
          exact (perm_append_singleton y _).symm
        · have := List.mem_range.1 hyr; omega
      have hm : P.dropLast ∈ (permutations' (List.range n)).map (List.map (up y)) := by
        rw [map_permutations']; exact mem_permutations'.2 hd
      obtain ⟨Q, hQ, hQe⟩ := mem_map.1 hm
      exact ⟨y, hyr, Q, mem_permutations'.1 hQ, by rw [hQe, hPy]⟩
    · rintro ⟨y, hy, Q, hQ, rfl⟩
      refine (perm_append_singleton y _).trans ?_
      refine Perm.trans ((hQ.map (up y)).cons y) (range_succ_perm n y ?_).symm
      have := List.mem_range.1 hy; omega

theorem length_filter_lt_perm (n y : ℕ) (hy : y ≤ n) (Q : List ℕ) (hQ : Q ~ List.range n) :
    ((Q.map (up y)).filter fun z => z < y).length = y := by
  rw [filter_map, length_map, (hQ.filter _).length_eq,
    filter_congr (q := fun z => decide (z < y))]
  · clear hQ
    induction n with
    | zero => simp; omega
    | succ n ih =>
      rw [range_succ, filter_append, length_append]
      rcases Nat.lt_or_ge n y with h | h
      · have hy' : y = n + 1 := by omega
        subst hy'
        rw [filter_eq_self.2 fun a ha => by have := List.mem_range.1 ha; simp; omega]
        simp
      · rw [ih h]; simp [Nat.not_lt.2 h]
  · intro z _
    by_cases h : z < y
    · simp [up, h]
    · simp [up, h]; omega

/-- The recursion behind Theorem 1: a new last term lands at each of the `n + 1`
blank nodes equally often. -/
theorem sum_shape_succ (n : ℕ) (G : Tree Unit → ℕ) :
    ((permutations' (List.range (n + 1))).map fun P => G (seqTree P).shape).sum =
      ((permutations' (List.range n)).map fun Q =>
        ∑ y ∈ Finset.range (n + 1), G (insAt (seqTree Q).shape y)).sum := by
  rw [sum_map_perm (perms_succ_last n), sum_map_flatMap, sum_range_list, sum_map_finset]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [List.map_map]
  refine sum_map_congr fun Q hQ => ?_
  have hQ' := mem_permutations'.1 hQ
  have hy' : y ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
  rw [Function.comp_apply, shape_seqTree_append _ _
    ((hQ'.nodup_iff.2 nodup_range).map (up_injective y)), length_filter_lt_perm n y hy' Q hQ',
    seqTree_map _ _ fun a _ b _ => up_lt_up y a b, shape_map]
  intro h
  obtain ⟨x, _, hx⟩ := mem_map.1 h
  exact up_ne y x hx

theorem size_shape_perm (n : ℕ) (Q : List ℕ) (hQ : Q ∈ permutations' (List.range n)) :
    (seqTree Q).shape.size = n := by
  have hQ' := mem_permutations'.1 hQ
  rw [size_shape, size_seqTree _ (hQ'.nodup_iff.2 nodup_range)]
  simpa using hQ'.length_eq

theorem length_perms (n : ℕ) : (permutations' (List.range n)).length = n ! := by
  rw [← (permutations_perm_permutations' _).length_eq, length_permutations, length_range]

/-- `V(n)`, the total open search length. -/
def V (n : ℕ) : ℕ := ((permutations' (List.range n)).map fun P => (seqTree P).shape.openSum).sum

/-- `V₀(n)`, the total length of the leftmost open paths. -/
def V₀ (n : ℕ) : ℕ :=
  ((permutations' (List.range n)).map fun P => (seqTree P).shape.leftLength).sum

theorem V_succ (n : ℕ) : V (n + 1) = (n + 2) * V n + 2 * (n + 1)! := by
  unfold V
  rw [sum_shape_succ, sum_map_congr
    (g := fun Q => (n + 2) * (seqTree Q).shape.openSum + 2 * (n + 1)), sum_map_add', sum_map_mul',
    sum_map_const', length_perms, Nat.factorial_succ]
  · ring
  · intro Q hQ
    have := sum_openSum_insAt (seqTree Q).shape
    rwa [size_shape_perm n Q hQ] at this

theorem V₀_succ (n : ℕ) : V₀ (n + 1) = (n + 1) * V₀ n + n ! := by
  unfold V₀
  rw [sum_shape_succ, sum_map_congr
    (g := fun Q => (n + 1) * (seqTree Q).shape.leftLength + 1), sum_map_add', sum_map_mul',
    sum_map_const', length_perms, Nat.mul_one]
  intro Q hQ
  have := sum_leftLength_insAt (seqTree Q).shape
  rwa [size_shape_perm n Q hQ] at this

/-! ### From a finite set to `0, …, n - 1` -/

section Transport

variable {α : Type*} [LinearOrder α]

/-- The number of elements of `S` below `x`. -/
def rk (S : Finset α) (x : α) : ℕ := (S.filter fun z => z < x).card

theorem rk_lt_rk (S : Finset α) {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    rk S a < rk S b ↔ a < b := by
  have mono : ∀ {a b : α}, a ∈ S → a < b → rk S a < rk S b := by
    intro a b ha hab
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab⟩
    · exact lt_irrefl a (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨ha, hab⟩))).2
  refine ⟨fun h => ?_, mono ha⟩
  rcases lt_trichotomy a b with h' | h' | h'
  · exact h'
  · subst h'; exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (mono hb h')) (lt_irrefl _)

theorem toList_map_rk (S : Finset α) : S.toList.map (rk S) ~ List.range S.card := by
  have hnd : (S.toList.map (rk S)).Nodup := by
    refine (nodup_map_iff_inj_on S.nodup_toList).2 fun a ha b hb hab => ?_
    rw [Finset.mem_toList] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab ((rk_lt_rk S ha hb).2 h).ne
    · exact h
    · exact absurd hab.symm ((rk_lt_rk S hb ha).2 h).ne
  refine (subperm_of_subset hnd fun k hk => ?_).perm_of_length_le (by simp)
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hk
  rw [List.mem_range]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact lt_irrefl x (Finset.mem_filter.1 (h (Finset.mem_toList.1 hx))).2

theorem perm_of_mem_orderings {S : Finset α} {R : List α} (h : R ∈ orderings S) :
    R ~ S.toList := mem_permutations.1 h

theorem nodup_of_mem_orderings {S : Finset α} {R : List α} (h : R ∈ orderings S) : R.Nodup :=
  (perm_of_mem_orderings h).nodup_iff.2 S.nodup_toList

theorem mem_of_mem_orderings {S : Finset α} {R : List α} (h : R ∈ orderings S) {x : α} :
    x ∈ R ↔ x ∈ S := (perm_of_mem_orderings h).mem_iff.trans Finset.mem_toList

theorem sum_orderings (S : Finset α) (H : List ℕ → ℕ) :
    ((orderings S).map fun R => H (R.map (rk S))).sum =
      ((permutations' (List.range S.card)).map H).sum := by
  rw [orderings, sum_map_perm (permutations_perm_permutations' _),
    ← sum_map_perm (toList_map_rk S).permutations', ← map_permutations', List.map_map]
  rfl

theorem sum_rk (S : Finset α) (K : ℕ → ℕ) :
    ∑ y ∈ S, K (rk S y) = ∑ i ∈ Finset.range S.card, K i := by
  rw [← sum_range_list, ← sum_map_perm (toList_map_rk S), List.map_map]
  exact (Finset.sum_map_toList S fun y => K (rk S y)).symm

theorem shape_map_rk {S : Finset α} {R : List α} (h : ∀ x ∈ R, x ∈ S) :
    (seqTree (R.map (rk S))).shape = (seqTree R).shape := by
  rw [seqTree_map _ _ fun a ha b hb => rk_lt_rk S (h a ha) (h b hb), shape_map]

/-- Sums over the trees of all orderings depend only on `|S|`. -/
theorem sum_shape_orderings (S : Finset α) (G : Tree Unit → ℕ) :
    ((orderings S).map fun R => G (seqTree R).shape).sum =
      ((permutations' (List.range S.card)).map fun P => G (seqTree P).shape).sum := by
  rw [← sum_orderings S fun P => G (seqTree P).shape]
  refine sum_map_congr fun R hR => ?_
  rw [shape_map_rk fun x hx => (mem_of_mem_orderings hR).1 hx]

/-- The count in the proof of Theorem 2 for an arbitrary set. -/
theorem sum_deleteSeq_orderings (S : Finset α) (n : ℕ) (hS : S.card = n + 1)
    (F : List ℕ → ℕ) (F' : List α → ℕ)
    (hF : ∀ y, ∀ Q ∈ permutations' (List.range n), F (Q.map (up y)) = F Q)
    (hF' : ∀ R : List α, (∀ x ∈ R, x ∈ S) → F' R = F (R.map (rk S))) :
    ((orderings S).map fun R => ∑ y ∈ S, F' (deleteSeq R y)).sum =
      (n + 1) ^ 2 * ((permutations' (List.range n)).map F).sum := by
  rw [← sum_deleteSeq n F hF, ← hS,
    ← sum_orderings S fun P => ∑ y ∈ Finset.range S.card, F (deleteSeq P y)]
  refine sum_map_congr fun R hR => ?_
  rw [← sum_rk S fun i => F (deleteSeq (R.map (rk S)) i)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hm := fun x => (mem_of_mem_orderings hR (x := x)).1
  rw [deleteSeq_map (rk S) R y (nodup_of_mem_orderings hR) ((mem_of_mem_orderings hR).2 hy)
    fun a ha b hb => rk_lt_rk S (hm a ha) (hm b hb)]
  exact hF' _ fun x hx => hm x (deleteSeq_subset R y hx)

/-- Theorem 2 for an arbitrary function of the tree shape. -/
theorem sum_delete_orderings (S : Finset α) (n : ℕ) (hS : S.card = n + 1) (G : Tree Unit → ℕ) :
    ((orderings S).map fun R => ∑ y ∈ S, G ((seqTree R).delete y).shape).sum =
      (n + 1) ^ 2 * ((permutations' (List.range n)).map fun P => G (seqTree P).shape).sum := by
  rw [← sum_deleteSeq_orderings S n hS (fun P => G (seqTree P).shape)
    (fun R => G (seqTree R).shape)]
  · refine sum_map_congr fun R hR => Finset.sum_congr rfl fun y hy => ?_
    rw [delete_seqTree_aux R (nodup_of_mem_orderings hR) y ((mem_of_mem_orderings hR).2 hy)]
  · intro y Q _
    rw [seqTree_map _ _ fun a _ b _ => up_lt_up y a b, shape_map]
  · intro R hR
    rw [shape_map_rk hR]

/-! ### Ranks -/

theorem ranks_map {β : Type*} [LinearOrder β] (g : α → β) (R : List α)
    (hg : ∀ a ∈ R, ∀ b ∈ R, (g a < g b ↔ a < b)) : ranks (R.map g) = ranks R := by
  rw [ranks, ranks, List.map_map]
  refine map_congr_left fun x hx => ?_
  rw [Function.comp_apply, filter_map, length_map]
  refine congrArg _ (filter_congr fun a ha => ?_)
  simp [hg a ha x hx]

theorem ranks_perm_range (n : ℕ) (Q : List ℕ) (hQ : Q ~ List.range n) : ranks Q = Q := by
  conv_rhs => rw [← map_id Q]
  refine map_congr_left fun x hx => ?_
  have hx' := List.mem_range.1 (hQ.mem_iff.1 hx)
  refine Eq.trans ?_ (length_filter_lt_perm n x hx'.le Q hQ)
  rw [filter_map, length_map]
  refine congrArg _ (filter_congr fun z _ => ?_)
  by_cases h : z < x
  · simp [up, h]
  · simp [up, h]; omega

/-! ### The path inspected by a deletion -/

theorem sum_deletionPath (R : List α) (hR : R.Nodup) :
    (R.map fun y => (seqTree R).deletionPathLength y).sum + (seqTree R).leftLength =
      (seqTree R).openSum := by
  induction R using seq_induction with
  | nil => simp [leftLength]
  | cons x xs h1 h2 =>
    rw [nodup_cons] at hR
    have split : ∀ f : α → ℕ, (xs.map f).sum =
        ((xs.filter fun z => z < x).map f).sum + ((xs.filter fun z => x < z).map f).sum := by
      intro f
      have hx := hR.1
      clear h1 h2 hR
      induction xs with
      | nil => rfl
      | cons a l ih =>
        simp only [mem_cons, not_or] at hx
        have := ih hx.2
        rcases lt_or_gt_of_ne hx.1 with h | h <;>
          simp only [filter_cons, h, not_lt_of_gt h, decide_true, decide_false, ite_true,
            Bool.false_eq_true, ite_false, map_cons, sum_cons] <;> omega
    have e1 : ((xs.filter fun z => z < x).map fun y => (seqTree (x :: xs)).deletionPathLength y).sum
        = ((xs.filter fun z => z < x).map fun y =>
            (seqTree (xs.filter fun z => z < x)).deletionPathLength y).sum +
          (xs.filter fun z => z < x).length := by
      rw [← Nat.mul_one (xs.filter fun z => z < x).length, ← sum_map_const', ← sum_map_add']
      refine sum_map_congr fun y hy => ?_
      have hyx : y < x := by simpa using (mem_filter.1 hy).2
      rw [seqTree_cons, deletionPathLength, ite_eq_left hyx]
    have e2 : ((xs.filter fun z => x < z).map fun y => (seqTree (x :: xs)).deletionPathLength y).sum
        = ((xs.filter fun z => x < z).map fun y =>
            (seqTree (xs.filter fun z => x < z)).deletionPathLength y).sum +
          (xs.filter fun z => x < z).length := by
      rw [← Nat.mul_one (xs.filter fun z => x < z).length, ← sum_map_const', ← sum_map_add']
      refine sum_map_congr fun y hy => ?_
      have hyx : x < y := by simpa using (mem_filter.1 hy).2
      rw [seqTree_cons, deletionPathLength, ite_eq_right (not_lt_of_gt hyx), ite_eq_left hyx]
    have e3 : (seqTree (x :: xs)).deletionPathLength x =
        (seqTree (xs.filter fun z => x < z)).leftLength + 1 := by
      rw [seqTree_cons, deletionPathLength, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    have h1' := h1 (hR.2.filter _)
    have h2' := h2 (hR.2.filter _)
    rw [map_cons, sum_cons, e3, split, e1, e2, seqTree_cons, leftLength, openSum_node,
      size_seqTree _ (hR.2.filter _), size_seqTree _ (hR.2.filter _), ← h1', ← h2']
    omega

theorem sum_deletionPath_orderings (S : Finset α) :
    ((orderings S).map fun R => ∑ y ∈ S, (seqTree R).deletionPathLength y).sum + V₀ S.card =
      V S.card := by
  unfold V V₀
  rw [← sum_shape_orderings S leftLength, ← sum_shape_orderings S openSum, ← sum_map_add']
  refine sum_map_congr fun R hR => ?_
  rw [openSum_shape, leftLength_shape, ← sum_deletionPath R (nodup_of_mem_orderings hR),
    sum_map_perm (perm_of_mem_orderings hR)]
  congr 1
  exact (Finset.sum_map_toList S _).symm

end Transport

end Hibbard1962
