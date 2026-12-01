module

public import Green88.SlotPartition
public import Green88.MatchedCoefficients
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.Floor.Defs

@[expose] public section

namespace Green88.MatchedComparison

open Finset DensityIntervals

theorem rank_lt (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl i)).card = i.val := by
  classical
  let f := S.orderEmbOfFin (k := S.card) rfl
  have he : (Iio i).image f = S.filter (· < f i) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl j, f.strictMono (mem_Iio.mp hj)⟩
    · intro ha
      obtain ⟨haS, haLt⟩ := mem_filter.mp ha
      have hm : a ∈ univ.image f := by simpa [f] using haS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨j, mem_Iio.mpr (f.lt_iff_lt.mp haLt), rfl⟩
  change (S.filter (· < f i)).card = _
  rw [← he, card_image_of_injective _ f.injective]
  simp

theorem rank_gt (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (S.orderEmbOfFin rfl i < ·)).card = S.card - i.val - 1 := by
  classical
  let f := S.orderEmbOfFin (k := S.card) rfl
  have he : (Ioi i).image f = S.filter (f i < ·) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl j, f.strictMono (mem_Ioi.mp hj)⟩
    · intro ha
      obtain ⟨haS, haLt⟩ := mem_filter.mp ha
      have hm : a ∈ univ.image f := by simpa [f] using haS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨j, mem_Ioi.mpr (f.lt_iff_lt.mp haLt), rfl⟩
  change (S.filter (f i < ·)).card = _
  rw [← he, card_image_of_injective _ f.injective]
  simp [Nat.sub_sub, Nat.add_comm]

def cutCost (F B : Finset ℕ) (g t : ℕ) : ℕ :=
  (F.filter (· < t)).card + (B.filter (t+g ≤ ·)).card

/-- A cut witnessing the matching size and a matching with that many pairs.
The two sides are allowed to contain a common slot. -/
theorem matching_at_cut (F B : Finset ℕ) {a b g : ℕ} (hab : a ≤ b+1-g)
    (hF : F ⊆ Icc a b) (hB : B ⊆ Icc a b) (hg : g ≤ b+1) :
    ∃ t, a ≤ t ∧ t+g ≤ b+1 ∧
      ∃ P : Finset (ℕ × ℕ), P.card = cutCost F B g t ∧
        Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
        Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
        ∀ p ∈ P, p.1 ∈ F ∧ p.2 ∈ B ∧ p.1+g ≤ p.2 := by
  classical
  let cuts := Icc a (b+1-g)
  have hca : a ∈ cuts := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hcb : b+1-g ∈ cuts := mem_Icc.mpr ⟨hab, le_rfl⟩
  let costs := cuts.image (cutCost F B g)
  have hne : costs.Nonempty := ⟨_, mem_image_of_mem _ hca⟩
  obtain ⟨t, htc, he⟩ := mem_image.mp (min'_mem costs hne)
  let m := cutCost F B g t
  have hmin : ∀ u ∈ cuts, m ≤ cutCost F B g u := by
    intro u hu
    change cutCost F B g t ≤ _
    rw [he]
    exact min'_le _ _ (mem_image_of_mem _ hu)
  have hmf : m ≤ F.card := by
    have h := hmin _ hcb
    have hempty : B.filter (b+1-g+g ≤ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hge⟩ := mem_filter.mp hp
      have hhi := (mem_Icc.mp (hB hp)).2
      omega
    simpa [cutCost, hempty] using h.trans (by
      simp only [cutCost, hempty, card_empty, add_zero]
      exact card_filter_le _ _)
  have hmb : m ≤ B.card := by
    refine (hmin _ hca).trans ?_
    have he : F.filter (· < a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hlo⟩ := mem_filter.mp hp
      exact (not_lt_of_ge (mem_Icc.mp (hF hp)).1) hlo
    simp only [cutCost, he, card_empty, zero_add]
    exact card_filter_le _ _
  let fi (i : Fin m) : Fin F.card := ⟨i.val, i.isLt.trans_le hmf⟩
  let bi (i : Fin m) : Fin B.card := ⟨B.card-m+i.val, by have := i.isLt; omega⟩
  let f (i : Fin m) := F.orderEmbOfFin rfl (fi i)
  let z (i : Fin m) := B.orderEmbOfFin rfl (bi i)
  have hf (i : Fin m) : f i ∈ F := orderEmbOfFin_mem _ _ _
  have hz (i : Fin m) : z i ∈ B := orderEmbOfFin_mem _ _ _
  have hp (i : Fin m) : f i + g ≤ z i := by
    by_contra! h
    let u := min (f i) (b+1-g)
    have ha' : a ≤ f i := (mem_Icc.mp (hF (hf i))).1
    have huc : u ∈ cuts := mem_Icc.mpr ⟨le_min ha' hab, min_le_right _ _⟩
    have hleft : (F.filter (· < u)).card ≤ i.val := by
      calc
        _ ≤ (F.filter (· < f i)).card := card_le_card (by
          intro x hx
          have hx' := mem_filter.mp hx
          exact mem_filter.mpr ⟨hx'.1, hx'.2.trans_le (min_le_left _ _)⟩)
        _ = _ := rank_lt F (fi i)
    have hright : (B.filter (u+g ≤ ·)).card ≤ m-i.val-1 := by
      by_cases heq : f i ≤ b+1-g
      · have hzu : z i < u+g := by simpa only [u, min_eq_left heq] using h
        calc
          _ ≤ (B.filter (z i < ·)).card := card_le_card (by
            intro y hy
            have hy' := mem_filter.mp hy
            exact mem_filter.mpr ⟨hy'.1, hzu.trans_le hy'.2⟩)
          _ = B.card-(bi i).val-1 := rank_gt B (bi i)
          _ = _ := by dsimp [bi]; have := i.isLt; omega
      · have hzero : B.filter (u+g ≤ ·) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hx, ht⟩ := mem_filter.mp hx
          have hcap := (mem_Icc.mp (hB hx)).2
          rw [show u = b+1-g from min_eq_right (by omega)] at ht
          omega
        simp [hzero]
    have hleast := hmin u huc
    unfold cutCost at hleast
    have := i.isLt
    omega
  have hfInj : Function.Injective f := by
    intro i j h
    have hh := congrArg (fun z : Fin F.card => z.val) ((F.orderEmbOfFin rfl).injective h)
    exact Fin.ext hh
  have hzInj : Function.Injective z := by
    intro i j h
    have h := congrArg Fin.val ((B.orderEmbOfFin rfl).injective h)
    apply Fin.ext
    change B.card-m+i.val = B.card-m+j.val at h
    omega
  let P := univ.image (fun i : Fin m => (f i, z i))
  have htc' := mem_Icc.mp htc
  refine ⟨t, htc'.1, by omega, P, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun i j h => hfInj (congrArg Prod.fst h))]
    simp [m]
  · intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [hfInj h]
  · intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [hzInj h]
  · intro p hp'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp'
    exact ⟨hf i, hz i, hp i⟩

end Green88.MatchedComparison
