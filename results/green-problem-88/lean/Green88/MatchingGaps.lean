module

public import Green88.MatchingCut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Green88.MatchedComparison

open Finset
open scoped BigOperators

noncomputable def offset (s : ℝ) (b : ℕ × ℕ) : ℕ :=
  ⌊separation s * ((b.2-b.1 : ℕ) : ℝ)⌋₊

theorem offset_le {s : ℝ} (hs : Admissible s) (b : ℕ × ℕ) :
    (offset s b : ℝ) ≤ separation s * ((Icc b.1 b.2).card : ℝ) := by
  unfold offset
  exact (Nat.floor_le (mul_nonneg (separation_nonneg hs) (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (by
      rw [Nat.card_Icc]
      exact_mod_cast (show b.2-b.1 ≤ b.2+1-b.1 by omega)) (separation_nonneg hs))

theorem offset_le_span {s : ℝ} (hs : Admissible s) (b : ℕ × ℕ) :
    offset s b ≤ b.2-b.1 := by
  unfold offset
  apply Nat.floor_le_of_le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (separation_lt_one hs).le
    (Nat.cast_nonneg (b.2-b.1) : (0 : ℝ) ≤ _)

/-- A cut splits its interval into left slots, a gap, and right slots. -/
structure BlockCuts {slots : Finset ℕ} (P : SlotPartition slots) (s : ℝ) where
  cut : ℕ × ℕ → ℕ
  within : ∀ b ∈ P.blocks, b.1 ≤ cut b ∧ cut b + offset s b ≤ b.2+1

namespace BlockCuts

variable {slots : Finset ℕ} {P : SlotPartition slots} {s : ℝ} (C : BlockCuts P s)

def leftPart (b : ℕ × ℕ) : Finset ℕ := Ico b.1 (C.cut b)
noncomputable def gapPart (b : ℕ × ℕ) : Finset ℕ := Ico (C.cut b) (C.cut b + offset s b)
noncomputable def rightPart (b : ℕ × ℕ) : Finset ℕ := Icc (C.cut b + offset s b) b.2

def left : Finset ℕ := P.blocks.biUnion C.leftPart
noncomputable def gap : Finset ℕ := P.blocks.biUnion C.gapPart
noncomputable def right : Finset ℕ := P.blocks.biUnion C.rightPart

theorem left_inside {b : ℕ × ℕ} (hb : b ∈ P.blocks) : C.leftPart b ⊆ Icc b.1 b.2 := by
  intro x hx
  have h := mem_Ico.mp hx
  have hw := (C.within b hb).2
  exact mem_Icc.mpr ⟨h.1, by omega⟩

theorem gap_inside {b : ℕ × ℕ} (hb : b ∈ P.blocks) : C.gapPart b ⊆ Icc b.1 b.2 := by
  intro x hx
  have h := mem_Ico.mp hx
  have hw := C.within b hb
  exact mem_Icc.mpr ⟨hw.1.trans h.1, by omega⟩

theorem right_inside {b : ℕ × ℕ} (hb : b ∈ P.blocks) : C.rightPart b ⊆ Icc b.1 b.2 := by
  intro x hx
  obtain ⟨h₀, h₁⟩ := mem_Icc.mp hx
  have hw := (C.within b hb).1
  exact mem_Icc.mpr ⟨by omega, h₁⟩

theorem piece_disjoint {f g : (ℕ × ℕ) → Finset ℕ}
    (hf : ∀ b ∈ P.blocks, f b ⊆ Icc b.1 b.2)
    (hg : ∀ b ∈ P.blocks, g b ⊆ Icc b.1 b.2)
    (hd : ∀ b ∈ P.blocks, Disjoint (f b) (g b)) :
    Disjoint (P.blocks.biUnion f) (P.blocks.biUnion g) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hy
  have he := P.block_unique hb hc (hf _ hb hxb) (hg _ hc hxc)
  subst c
  exact disjoint_left.mp (hd b hb) hxb hxc

theorem left_gap_disjoint : Disjoint C.left C.gap := by
  apply piece_disjoint (fun _ => C.left_inside) (fun _ => C.gap_inside)
  intro b hb
  rw [disjoint_left]
  intro x hx hy
  exact (not_lt_of_ge (mem_Ico.mp hy).1) (mem_Ico.mp hx).2

theorem left_right_disjoint : Disjoint C.left C.right := by
  apply piece_disjoint (fun _ => C.left_inside) (fun _ => C.right_inside)
  intro b hb
  rw [disjoint_left]
  intro x hx hy
  have h₁ := (mem_Ico.mp hx).2
  have h₂ := (mem_Icc.mp hy).1
  omega

theorem gap_right_disjoint : Disjoint C.gap C.right := by
  apply piece_disjoint (fun _ => C.gap_inside) (fun _ => C.right_inside)
  intro b hb
  rw [disjoint_left]
  intro x hx hy
  exact (not_lt_of_ge (mem_Icc.mp hy).1) (mem_Ico.mp hx).2

theorem pieces : C.left ∪ C.gap ∪ C.right = slots := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, h⟩ := mem_biUnion.mp hx
        exact (P.inside _ hb).2 (C.left_inside hb h)
      · obtain ⟨b, hb, h⟩ := mem_biUnion.mp hx
        exact (P.inside _ hb).2 (C.gap_inside hb h)
    · obtain ⟨b, hb, h⟩ := mem_biUnion.mp hx
      exact (P.inside _ hb).2 (C.right_inside hb h)
  · intro hx
    obtain ⟨b, hb, hx⟩ := P.cover x hx
    have hm := mem_Icc.mp hx
    by_cases hl : x < C.cut b
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨b, hb, mem_Ico.mpr ⟨hm.1, hl⟩⟩))
    by_cases hg : x < C.cut b + offset s b
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨b, hb, mem_Ico.mpr ⟨by omega, hg⟩⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem_Icc.mpr ⟨by omega, hm.2⟩⟩)

theorem sum_card_piece (f : (ℕ × ℕ) → Finset ℕ) (hf : ∀ b ∈ P.blocks, f b ⊆ Icc b.1 b.2)
    (A : Finset ℕ) :
    ∑ b ∈ P.blocks, (f b ∩ A).card = ((P.blocks.biUnion f) ∩ A).card := by
  rw [← card_biUnion (P.parts_disjoint Subset.rfl fun b hb => inter_subset_left.trans (hf b hb))]
  congr 1
  ext x
  simp only [mem_biUnion, mem_inter]
  constructor
  · rintro ⟨b, hb, h, ha⟩
    exact ⟨⟨b,hb,h⟩,ha⟩
  · rintro ⟨⟨b,hb,h⟩,ha⟩
    exact ⟨b,hb,h,ha⟩

theorem gap_count : (C.gap.card : ℝ) = ∑ b ∈ P.blocks, (offset s b : ℝ) := by
  have he : C.gap.card = ∑ b ∈ P.blocks, offset s b := by
    rw [gap, card_biUnion (P.parts_disjoint Subset.rfl (fun _ => C.gap_inside))]
    apply sum_congr rfl
    intro b hb
    simp [gapPart, Nat.card_Ico]
  exact_mod_cast he

theorem three_counts (O : Finset ℕ) (hO : O ⊆ slots) :
    (C.left ∩ O).card + (C.gap ∩ O).card + (C.right ∩ O).card = O.card := by
  have h₁ : Disjoint (C.left ∩ O) (C.gap ∩ O) :=
    C.left_gap_disjoint.mono inter_subset_left inter_subset_left
  have h₂ : Disjoint ((C.left ∩ O) ∪ (C.gap ∩ O)) (C.right ∩ O) := by
    rw [disjoint_union_left]
    exact ⟨C.left_right_disjoint.mono inter_subset_left inter_subset_left,
      C.gap_right_disjoint.mono inter_subset_left inter_subset_left⟩
  rw [← card_union_of_disjoint h₁, ← card_union_of_disjoint h₂]
  congr 1
  ext x
  have he := C.pieces
  rw [← he] at hO
  simp only [mem_inter, mem_union]
  constructor
  · tauto
  · intro hx
    have hh := hO hx
    simp only [mem_union] at hh
    tauto

theorem cut_count (F B : Finset ℕ) :
    (∑ b ∈ P.blocks, cutCost (F ∩ Icc b.1 b.2) (B ∩ Icc b.1 b.2) (offset s b) (C.cut b)) =
      (C.left ∩ F).card + (C.right ∩ B).card := by
  have hL (b : ℕ × ℕ) (hb : b ∈ P.blocks) :
      (F ∩ Icc b.1 b.2).filter (· < C.cut b) = C.leftPart b ∩ F := by
    ext x
    have h := (C.within b hb).2
    simp only [mem_filter, mem_inter, leftPart, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨hF,hlo,_⟩,ht⟩
      exact ⟨⟨hlo,ht⟩,hF⟩
    · rintro ⟨⟨hlo,ht⟩,hF⟩
      exact ⟨⟨hF,hlo,by omega⟩,ht⟩
  have hR (b : ℕ × ℕ) (hb : b ∈ P.blocks) :
      (B ∩ Icc b.1 b.2).filter (C.cut b + offset s b ≤ ·) = C.rightPart b ∩ B := by
    ext x
    have h := (C.within b hb).1
    simp only [mem_filter, mem_inter, rightPart, mem_Icc]
    constructor
    · rintro ⟨⟨hB,_,hhi⟩,ht⟩
      exact ⟨⟨ht,hhi⟩,hB⟩
    · rintro ⟨⟨ht,hhi⟩,hB⟩
      exact ⟨⟨hB,by omega,hhi⟩,ht⟩
  calc
    _ = ∑ b ∈ P.blocks, ((C.leftPart b ∩ F).card + (C.rightPart b ∩ B).card) := by
      apply sum_congr rfl
      intro b hb
      rw [cutCost, hL b hb, hR b hb]
    _ = _ := by
      rw [sum_add_distrib, sum_card_piece C.leftPart (fun _ => C.left_inside),
        sum_card_piece C.rightPart (fun _ => C.right_inside)]
      rfl

/-- All gaps in blocks meeting one of the core intervals lie in the cores.
Counting each such block once gives the available gap correction. -/
theorem gap_correction {K : Finset ℕ} (hK : K ⊆ slots) {z : ℝ} (hz : 0 ≤ z)
    (hrate : ∀ b ∈ P.blocks, (offset s b : ℝ) ≤ z * ((Icc b.1 b.2).card : ℝ))
    (hcore : ∀ x ∈ K, ∃ a ∈ C.left, ∃ b ∈ C.right, x ∈ Icc a b ∧ Icc a b ⊆ K) :
    z * (K.card : ℝ) - ((C.gap ∩ K).card : ℝ) ≤
      z * (slots.card : ℝ) - (C.gap.card : ℝ) := by
  classical
  let touch := P.blocks.filter (fun b => (Icc b.1 b.2 ∩ K).Nonempty)
  have ht : touch ⊆ P.blocks := filter_subset _ _
  have hcover : K ⊆ touch.biUnion (fun b => Icc b.1 b.2) := by
    intro x hx
    obtain ⟨b, hb, h⟩ := P.cover x (hK hx)
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, x, mem_inter.mpr ⟨h, hx⟩⟩, h⟩
  have hgaps : touch.biUnion C.gapPart ⊆ C.gap ∩ K := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hy
    obtain ⟨x, hxx⟩ := (mem_filter.mp hc).2
    have hx := mem_inter.mp hxx
    obtain ⟨a, ha, b, hb, hab, hsub⟩ := hcore x hx.2
    have hax := (mem_Icc.mp hab).1
    have hxb := (mem_Icc.mp hab).2
    have hy' := mem_Icc.mp (C.gap_inside (ht hc) hyc)
    have hycut := mem_Ico.mp hyc
    have hxc := mem_Icc.mp hx.1
    have hya : a ≤ y := by
      by_contra! h
      obtain ⟨p, hp, hap⟩ := mem_biUnion.mp ha
      have he := P.block_unique hp (ht hc) (C.left_inside hp hap)
        (mem_Icc.mpr ⟨by omega, by omega⟩)
      have ha' := (mem_Ico.mp (he ▸ hap)).2
      omega
    have hyb : y ≤ b := by
      by_contra! h
      obtain ⟨p, hp, hbp⟩ := mem_biUnion.mp hb
      have he := P.block_unique hp (ht hc) (C.right_inside hp hbp)
        (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hb' := (mem_Icc.mp (he ▸ hbp)).1
      omega
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨c, ht hc, hyc⟩, hsub (mem_Icc.mpr ⟨hya, hyb⟩)⟩
  have hspan : (K.card : ℝ) ≤ ∑ b ∈ touch, ((Icc b.1 b.2).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hguard : (∑ b ∈ touch, (offset s b : ℝ)) ≤ ((C.gap ∩ K).card : ℝ) := by
    have he : (touch.biUnion C.gapPart).card = ∑ b ∈ touch, offset s b := by
      rw [card_biUnion (P.parts_disjoint ht (fun b hb => C.gap_inside (ht hb)))]
      apply sum_congr rfl
      intro b hb
      simp [gapPart, Nat.card_Ico]
    exact_mod_cast he ▸ card_le_card hgaps
  have hsum : (∑ b ∈ touch,
      (z * ((Icc b.1 b.2).card : ℝ) - (offset s b : ℝ))) ≤
      ∑ b ∈ P.blocks, (z * ((Icc b.1 b.2).card : ℝ) - (offset s b : ℝ)) := by
    exact sum_le_sum_of_subset_of_nonneg ht (fun b hb _ => sub_nonneg.mpr (hrate b hb))
  have hfull : (∑ b ∈ P.blocks, ((Icc b.1 b.2).card : ℝ)) = (slots.card : ℝ) := by
    have he : (∑ b ∈ P.blocks, (Icc b.1 b.2).card) = slots.card := by
      rw [← P.sum_card_inter slots Subset.rfl]
      apply sum_congr rfl
      intro b hb
      rw [inter_eq_left.mpr (P.inside b hb).2]
    exact_mod_cast he
  simp only [sum_sub_distrib, ← mul_sum, hfull, ← C.gap_count] at hsum
  linarith only [hsum, hguard, mul_le_mul_of_nonneg_left hspan hz]

end BlockCuts
end Green88.MatchedComparison
