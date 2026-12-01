module

public import Green88.ExtremalFunctions
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace Green88

open Finset
open scoped BigOperators

/-- Boxes can be concatenated on two axes and share the entire third axis. -/
theorem boxMaximum_append_two (a b c d h : ℕ) :
    boxMaximum ![a,b,h] + boxMaximum ![c,d,h] ≤ boxMaximum ![a+c,b+d,h] := by
  classical
  obtain ⟨S, hS, hs, hsc⟩ := boxMaximum_attained ![a,b,h]
  obtain ⟨T, hT, ht, htc⟩ := boxMaximum_attained ![c,d,h]
  let translate (p : Fin 3 → ℕ) : Fin 3 → ℕ := ![a+p 0,b+p 1,p 2]
  have htr : Function.Injective translate := by
    intro x y e
    funext i
    have he := congrFun e i
    fin_cases i <;> simpa [translate] using he
  have inc (x y : Fin 3 → ℕ) (i : Fin 3) (he : x i < y i) : translate x i < translate y i := by
    fin_cases i <;> simpa [translate] using he
  have disj : Disjoint S (T.image translate) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p, _, rfl⟩ := mem_image.mp hy
    have h0 := hs (translate p) hx 0
    change a+p 0 < a at h0
    omega
  apply le_boxMaximum
  refine ⟨S ∪ T.image translate, ?_, ?_, ?_⟩
  · have cross {x y : Fin 3 → ℕ} (hx : x ∈ S) (hy : y ∈ T.image translate) :
        TwoLess x y := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      have ha := hs x hx 0
      have hb := hs x hx 1
      change x 0 < a at ha
      change x 1 < b at hb
      exact ⟨0, 1, by decide, by change x 0 < a+p 0; omega, by change x 1 < b+p 1; omega⟩
    intro x hx y hy hne
    rcases mem_union.mp hx with hxs | hxt <;> rcases mem_union.mp hy with hys | hyt
    · exact hS hxs hys hne
    · exact Or.inl (cross hxs hyt)
    · exact Or.inr (cross hys hxt)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hxt
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hyt
      rcases hT hu hv (fun e => hne (congrArg translate e)) with h | h
      · obtain ⟨i,j,hn,hi,hj⟩ := h
        exact Or.inl ⟨i,j,hn,inc _ _ _ hi,inc _ _ _ hj⟩
      · obtain ⟨i,j,hn,hi,hj⟩ := h
        exact Or.inr ⟨i,j,hn,inc _ _ _ hi,inc _ _ _ hj⟩
  · intro x hx i
    rcases mem_union.mp hx with he | he
    · have hb := hs x he i
      fin_cases i
      · change x 0 < a+c
        change x 0 < a at hb
        omega
      · change x 1 < b+d
        change x 1 < b at hb
        omega
      · exact hb
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp he
      have hb := ht u hu i
      fin_cases i
      · change a+u 0 < a+c
        change u 0 < c at hb
        omega
      · change b+u 1 < b+d
        change u 1 < d at hb
        omega
      · exact hb
  · rw [card_union_of_disjoint disj, card_image_of_injective _ htr, hsc, htc]

private theorem sum_boxes_le {J : Type*} (s : Finset J) (a b : J → ℕ) (h : ℕ) :
    (∑ j ∈ s, boxMaximum ![a j,b j,h]) ≤
      boxMaximum ![∑ j ∈ s, a j, ∑ j ∈ s, b j, h] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (Nat.add_le_add_left ih _).trans (boxMaximum_append_two ..)

private def scale : ℚ := 94/95

private theorem scale_balance (t : ℕ) :
    (∑ j ∈ range t, scale ^ j) + 95 * scale ^ t = 95 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    norm_num [scale] at ih ⊢
    linarith only [ih]

private def used (f : ℕ → Fin 95) (t : ℕ) (slot : Fin 95) : ℚ :=
  ∑ j ∈ (range t).filter (fun j => f j = slot), scale ^ j

private theorem sum_used (f : ℕ → Fin 95) (t : ℕ) :
    (∑ slot : Fin 95, used f t slot) = ∑ j ∈ range t, scale ^ j := by
  simp only [used, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  have he : univ.filter (fun slot : Fin 95 => f j = slot) = {f j} := by
    ext slot
    simp [eq_comm]
  rw [he, sum_singleton]

private theorem assign_bins (t : ℕ) :
    ∃ f : ℕ → Fin 95, ∀ slot, used f t slot ≤ 1 := by
  induction t with
  | zero => exact ⟨fun _ => 0, fun _ => by simp [used]⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    have avail : ∃ slot, used f t slot + scale ^ t ≤ 1 := by
      by_contra! h
      have hsum : (∑ _slot : Fin 95, (1 : ℚ)) < ∑ slot : Fin 95, (used f t slot + scale ^ t) :=
        sum_lt_sum_of_nonempty (by simp : (univ : Finset (Fin 95)).Nonempty) (fun j _ => h j)
      rw [sum_add_distrib, sum_used] at hsum
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
      change (95 : ℚ) < _ at hsum
      norm_num only [Nat.cast_ofNat] at hsum
      rw [scale_balance t] at hsum
      exact (lt_irrefl _ hsum)
    obtain ⟨slot, hs⟩ := avail
    let g := Function.update f t slot
    have he (j : ℕ) (hj : j ∈ range t) : g j = f j :=
      Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hj)) _ _
    refine ⟨g, ?_⟩
    intro b
    unfold used
    simp only [sum_filter, sum_range_succ]
    have ho : (∑ j ∈ range t, if g j = b then scale ^ j else 0) = used f t b := by
      rw [used, sum_filter]
      exact sum_congr rfl (fun j hj => by rw [he j hj])
    rw [ho, show g t = slot from Function.update_self _ _ _]
    by_cases e : slot = b
    · subst b
      simpa using hs
    · simpa [e] using hf b

/-- The sum of the extremal sizes of a sequence of boxes whose first two
sides contract by 94/95 and whose third side stays fixed. -/
theorem boxMaximum_contract_sum (N : ℕ) (n : Fin 3 → ℕ) (r : ℕ → Fin 3 → ℕ)
    (h₀ : ∀ t, (r t 0 : ℚ) ≤ (94/95 : ℚ)^t * n 0)
    (h₁ : ∀ t, (r t 1 : ℚ) ≤ (94/95 : ℚ)^t * n 1)
    (h₂ : ∀ t, r t 2 = n 2) :
    ∑ t ∈ range N, boxMaximum (r t) ≤ 95 * boxMaximum n := by
  classical
  obtain ⟨f, hf⟩ := assign_bins N
  let group (slot : Fin 95) := (range N).filter fun j => f j = slot
  have hfit (i : Fin 3) (slot : Fin 95)
      (hc : ∀ t, (r t i : ℚ) ≤ scale ^ t * n i) :
      (∑ t ∈ group slot, r t i) ≤ n i := by
    have ht : (∑ t ∈ group slot, (r t i : ℚ)) ≤ n i := calc
      _ ≤ ∑ t ∈ group slot, scale ^ t * n i := sum_le_sum (fun j _ => hc j)
      _ = used f N slot * n i := by rw [used, sum_mul]
      _ ≤ 1 * (n i : ℚ) := mul_le_mul_of_nonneg_right (hf slot) (by positivity)
      _ = _ := one_mul _
    exact_mod_cast ht
  have hrep (j : ℕ) : r j = ![r j 0,r j 1,n 2] := by
    funext i
    fin_cases i <;> simp [h₂]
  have hgroup (slot : Fin 95) : ∑ t ∈ group slot, boxMaximum (r t) ≤ boxMaximum n := by
    have hb := sum_boxes_le (group slot) (fun t => r t 0) (fun t => r t 1) (n 2)
    have hc : ∀ i, ![∑ t ∈ group slot, r t 0, ∑ t ∈ group slot, r t 1, n 2] i ≤ n i := by
      intro i
      fin_cases i
      · exact hfit 0 slot h₀
      · exact hfit 1 slot h₁
      · exact le_refl _
    calc
      _ = ∑ t ∈ group slot, boxMaximum ![r t 0,r t 1,n 2] := sum_congr rfl (fun j _ => by rw [← hrep])
      _ ≤ _ := hb.trans (boxMaximum_mono hc)
  calc
    _ = ∑ slot : Fin 95, ∑ t ∈ group slot, boxMaximum (r t) := by
      exact (sum_fiberwise_of_maps_to (t := (univ : Finset (Fin 95))) (g := f)
        (fun _ _ => mem_univ _) (fun t => boxMaximum (r t))).symm
    _ ≤ ∑ _slot : Fin 95, boxMaximum n := sum_le_sum (fun b _ => hgroup b)
    _ = _ := by simp

end Green88
