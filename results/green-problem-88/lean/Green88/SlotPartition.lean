module

public import Green88.DensityIntervals

@[expose] public section

namespace Green88

open Finset
open scoped BigOperators

/-- A partition of a finite set of slots into nonempty integer intervals. -/
structure SlotPartition (slots : Finset ℕ) where
  blocks : Finset (ℕ × ℕ)
  inside : ∀ b ∈ blocks, b.1 ≤ b.2 ∧ Icc b.1 b.2 ⊆ slots
  cover : ∀ x ∈ slots, ∃ b ∈ blocks, x ∈ Icc b.1 b.2
  separated : ∀ b ∈ blocks, ∀ c ∈ blocks, b ≠ c → b.2 < c.1 ∨ c.2 < b.1

namespace SlotPartition

variable {slots : Finset ℕ} (P : SlotPartition slots)

theorem block_unique {b c : ℕ × ℕ} (hb : b ∈ P.blocks) (hc : c ∈ P.blocks)
    {x : ℕ} (hxb : x ∈ Icc b.1 b.2) (hxc : x ∈ Icc c.1 c.2) : b = c := by
  by_contra hn
  have h₁ := mem_Icc.mp hxb
  have h₂ := mem_Icc.mp hxc
  rcases P.separated b hb c hc hn with h | h <;> omega

theorem parts_disjoint {B : Finset (ℕ × ℕ)} (hB : B ⊆ P.blocks)
    {f : ℕ × ℕ → Finset ℕ} (hf : ∀ b ∈ B, f b ⊆ Icc b.1 b.2) :
    (B : Set (ℕ × ℕ)).PairwiseDisjoint f := by
  intro a ha b hb h
  change Disjoint (f a) (f b)
  rw [disjoint_left]
  intro x hxa hxb
  exact h (P.block_unique (hB ha) (hB hb) (hf a ha hxa) (hf b hb hxb))

theorem sum_card_inter (A : Finset ℕ) (hs : A ⊆ slots) :
    ∑ b ∈ P.blocks, (Icc b.1 b.2 ∩ A).card = A.card := by
  have hu : P.blocks.biUnion (fun b => Icc b.1 b.2 ∩ A) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, _, h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp h).2
    · intro hx
      obtain ⟨b, hb, h⟩ := P.cover x (hs hx)
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨h, hx⟩⟩
  rw [← card_biUnion (P.parts_disjoint Subset.rfl (fun _ _ => inter_subset_left)), hu]

private noncomputable def runEnds (s : Finset ℕ) (x : s) : ℕ × ℕ := by
  classical
  let left := s.filter fun a => a ≤ x.val ∧ Icc a x.val ⊆ s
  let right := s.filter fun b => x.val ≤ b ∧ Icc x.val b ⊆ s
  have hl : x.val ∈ left := by simp [left, x.prop]
  have hr : x.val ∈ right := by simp [right, x.prop]
  exact (left.min' ⟨x.val, hl⟩, right.max' ⟨x.val, hr⟩)

private theorem runEnds_inner (s : Finset ℕ) (x : s) :
    (runEnds s x).1 ≤ x.val ∧ x.val ≤ (runEnds s x).2 ∧
      Icc (runEnds s x).1 (runEnds s x).2 ⊆ s := by
  classical
  have hl := mem_filter.mp (min'_mem
    (s.filter fun a => a ≤ x.val ∧ Icc a x.val ⊆ s)
    ⟨x.val, by simp [x.prop]⟩)
  have hr := mem_filter.mp (max'_mem
    (s.filter fun b => x.val ≤ b ∧ Icc x.val b ⊆ s)
    ⟨x.val, by simp [x.prop]⟩)
  change _ ∧ (runEnds s x).1 ≤ x.val ∧ Icc (runEnds s x).1 x.val ⊆ s at hl
  change _ ∧ x.val ≤ (runEnds s x).2 ∧ Icc x.val (runEnds s x).2 ⊆ s at hr
  refine ⟨hl.2.1, hr.2.1, ?_⟩
  intro t ht
  obtain ⟨h₀, h₁⟩ := mem_Icc.mp ht
  rcases le_total t x.val with h | h
  · exact hl.2.2 (mem_Icc.mpr ⟨h₀, h⟩)
  · exact hr.2.2 (mem_Icc.mpr ⟨h, h₁⟩)

private theorem runEnds_outer {s : Finset ℕ} {x : s} {a b : ℕ}
    (ha : a ≤ x.val) (hb : x.val ≤ b) (hs : Icc a b ⊆ s) :
    (runEnds s x).1 ≤ a ∧ b ≤ (runEnds s x).2 := by
  classical
  have ham : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, ha.trans hb⟩
  have hbm : b ∈ Icc a b := mem_Icc.mpr ⟨ha.trans hb, le_rfl⟩
  have ha' : a ∈ s.filter (fun a => a ≤ x.val ∧ Icc a x.val ⊆ s) :=
    mem_filter.mpr ⟨hs ham, ha, (Icc_subset_Icc le_rfl hb).trans hs⟩
  have hb' : b ∈ s.filter (fun b => x.val ≤ b ∧ Icc x.val b ⊆ s) :=
    mem_filter.mpr ⟨hs hbm, hb, (Icc_subset_Icc ha le_rfl).trans hs⟩
  exact ⟨min'_le _ _ ha', le_max' _ _ hb'⟩

/-- Consecutive runs of a finite set of integer slots, with both neighboring
slots excluded whenever they exist. -/
theorem maximal_runs (s : Finset ℕ) :
    ∃ P : SlotPartition s, ∀ b ∈ P.blocks, (b.1 = 0 ∨ b.1-1 ∉ s) ∧ b.2+1 ∉ s := by
  classical
  let blocks := s.attach.image (runEnds s)
  have hin (b : ℕ × ℕ) (hb : b ∈ blocks) :
      ∃ x : s, runEnds s x = b := by
    obtain ⟨x, _, hx⟩ := mem_image.mp hb
    exact ⟨x, hx⟩
  refine ⟨⟨blocks, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨x, rfl⟩ := hin b hb
    obtain ⟨hl, hr, hs⟩ := runEnds_inner s x
    exact ⟨hl.trans hr, hs⟩
  · intro x hx
    let y : s := ⟨x, hx⟩
    obtain ⟨hl, hr, _⟩ := runEnds_inner s y
    exact ⟨runEnds s y, mem_image_of_mem _ (mem_attach _ _), mem_Icc.mpr ⟨hl, hr⟩⟩
  · intro b hb c hc hne
    obtain ⟨x, rfl⟩ := hin b hb
    obtain ⟨y, rfl⟩ := hin c hc
    let a := runEnds s x
    let b := runEnds s y
    change a.2 < b.1 ∨ b.2 < a.1
    change a ≠ b at hne
    by_contra! h
    obtain ⟨hxl, hxr, hx⟩ := runEnds_inner s x
    obtain ⟨hyl, hyr, hy⟩ := runEnds_inner s y
    change a.1 ≤ x.val at hxl
    change x.val ≤ a.2 at hxr
    change b.1 ≤ y.val at hyl
    change y.val ≤ b.2 at hyr
    have hu : Icc (min a.1 b.1) (max a.2 b.2) ⊆ s := by
      intro t ht
      have hl := (mem_Icc.mp ht).1
      have hr := (mem_Icc.mp ht).2
      by_cases hta : a.1 ≤ t ∧ t ≤ a.2
      · exact hx (mem_Icc.mpr hta)
      · have htb : b.1 ≤ t ∧ t ≤ b.2 := by omega
        exact hy (mem_Icc.mpr htb)
    have ex := runEnds_outer (x := x) ((min_le_left _ _).trans hxl)
      (hxr.trans (le_max_left _ _)) hu
    have ey := runEnds_outer (x := y) ((min_le_right _ _).trans hyl)
      (hyr.trans (le_max_right _ _)) hu
    change a.1 ≤ min a.1 b.1 ∧ max a.2 b.2 ≤ a.2 at ex
    change b.1 ≤ min a.1 b.1 ∧ max a.2 b.2 ≤ b.2 at ey
    exact hne (Prod.ext (by omega) (by omega))
  · intro b hb
    obtain ⟨x, rfl⟩ := hin b hb
    let b := runEnds s x
    obtain ⟨hl, hr, hs⟩ := runEnds_inner s x
    change b.1 ≤ x.val at hl
    change x.val ≤ b.2 at hr
    change Icc b.1 b.2 ⊆ s at hs
    change (b.1 = 0 ∨ b.1-1 ∉ s) ∧ b.2+1 ∉ s
    refine ⟨?_, ?_⟩
    · by_cases hz : b.1 = 0
      · exact Or.inl hz
      right
      intro hm
      have he : Icc (b.1-1) b.2 ⊆ s := by
        intro t ht
        have h := mem_Icc.mp ht
        by_cases hlt : t < b.1
        · have eq : t = b.1-1 := by omega
          exact eq ▸ hm
        · exact hs (mem_Icc.mpr ⟨by omega, h.2⟩)
      have ho := (runEnds_outer (x := x) (a := b.1-1) (b := b.2) (by omega) hr he).1
      change b.1 ≤ b.1-1 at ho
      omega
    · intro hm
      have he : Icc b.1 (b.2+1) ⊆ s := by
        intro t ht
        have h := mem_Icc.mp ht
        by_cases hlt : b.2 < t
        · have eq : t = b.2+1 := by omega
          exact eq ▸ hm
        · exact hs (mem_Icc.mpr ⟨h.1, by omega⟩)
      have ho := (runEnds_outer (x := x) (a := b.1) (b := b.2+1) hl (by omega) he).2
      change b.2+1 ≤ b.2 at ho
      omega

end SlotPartition
end Green88
