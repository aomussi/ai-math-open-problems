module

public import Green88.MatchingGaps
public import Green88.MatchingRunCharge

@[expose] public section

namespace Green88.MatchedComparison

open Finset DensityIntervals
open scoped BigOperators

noncomputable def forwardSlots (k : ℕ) (O : Finset ℕ) (s : ℝ) : Finset ℕ := by
  classical
  exact O.filter (ForwardGood O s⁻¹ k)

noncomputable def backwardSlots (O : Finset ℕ) (s : ℝ) : Finset ℕ := by
  classical
  exact O.filter (BackwardGood O (s⁻¹-1))

theorem mem_forwardSlots {k : ℕ} {O : Finset ℕ} {s : ℝ} {t : ℕ} :
    t ∈ forwardSlots k O s ↔ t ∈ O ∧ ForwardGood O s⁻¹ k t := by
  classical
  exact mem_filter

theorem mem_backwardSlots {O : Finset ℕ} {s : ℝ} {t : ℕ} :
    t ∈ backwardSlots O s ↔ t ∈ O ∧ BackwardGood O (s⁻¹-1) t := by
  classical
  exact mem_filter

set_option maxHeartbeats 1000000 in
private theorem cut_deficit {k : ℕ} {P : SlotPartition (Icc 1 k)} {s : ℝ}
    (hs : Admissible s) (C : BlockCuts P s) (O : Finset ℕ) (hO : O ⊆ Icc 1 k) :
    (1-separation s) * ((O.card : ℝ) - deficitCoefficient s * (((Icc 1 k) \ O).card : ℝ))
      ≤ ∑ b ∈ P.blocks, (cutCost (forwardSlots k O s ∩ Icc b.1 b.2)
        (backwardSlots O s ∩ Icc b.1 b.2) (offset s b) (C.cut b) : ℝ) := by
  classical
  let F := forwardSlots k O s
  let B := backwardSlots O s
  let κ := s⁻¹
  let ν := s⁻¹-1
  let N := ((C.left ∩ O) \ F) ∪ ((C.right ∩ O) \ B)
  let W := Icc 1 k \ O
  let z := separation s
  let dirty := (Icc 1 k).filter (fun t => ¬(t ∈ O ∧ ForwardGood O κ k t ∧ BackwardGood O ν t))
  have hn (t : ℕ) (ht : t ∈ N) : t ∈ O ∧
      ((t ∈ C.left ∧ ¬ForwardGood O κ k t) ∨ (t ∈ C.right ∧ ¬BackwardGood O ν t)) := by
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨hm, h⟩ := mem_sdiff.mp ht
      have hm' := mem_inter.mp hm
      exact ⟨hm'.2, Or.inl ⟨hm'.1, fun hg => h (mem_forwardSlots.mpr ⟨hm'.2,hg⟩)⟩⟩
    · obtain ⟨hm, h⟩ := mem_sdiff.mp ht
      have hm' := mem_inter.mp hm
      exact ⟨hm'.2, Or.inr ⟨hm'.1, fun hg => h (mem_backwardSlots.mpr ⟨hm'.2,hg⟩)⟩⟩
  have hnD : N ⊆ dirty := by
    intro t ht
    have h := hn t ht
    exact mem_filter.mpr ⟨hO h.1, fun hc => h.2.elim (fun hh => hh.2 hc.2.1) (fun hh => hh.2 hc.2.2)⟩
  have hnG : N ⊆ O \ C.gap := by
    intro t ht
    obtain ⟨ho, h⟩ := hn t ht
    exact mem_sdiff.mpr ⟨ho, fun hg => h.elim
      (fun hl => disjoint_left.mp C.left_gap_disjoint hl.1 hg)
      (fun hr => disjoint_left.mp C.gap_right_disjoint hg hr.1)⟩
  have hwD : W ⊆ dirty := by
    intro t ht
    exact mem_filter.mpr ⟨(mem_sdiff.mp ht).1, fun h => (mem_sdiff.mp ht).2 h.1⟩
  obtain ⟨D, hD⟩ := SlotPartition.maximal_runs dirty
  have hlocal (b : ℕ × ℕ) (hb : b ∈ D.blocks) :
      ∃ K ⊆ Icc b.1 b.2,
        (K=∅ ∨ ∃ x ∈ C.left, ∃ y ∈ C.right, K=Icc x y) ∧
        (K.card : ℝ) ≤ (1+κ+ν) * ((K \ O).card : ℝ) ∧
        (((N ∩ Icc b.1 b.2) \ K).card : ℝ) ≤ κ * (((Icc b.1 b.2 \ K) \ O).card : ℝ) := by
    obtain ⟨hab, hsub⟩ := D.inside b hb
    have alo := (mem_Icc.mp (mem_filter.mp (hsub (mem_Icc.mpr ⟨le_rfl, hab⟩))).1).1
    have bhi := (mem_Icc.mp (mem_filter.mp (hsub (mem_Icc.mpr ⟨hab, le_rfl⟩))).1).2
    have hbefore : b.1=1 ∨ BackwardGood O ν (b.1-1) := by
      by_cases he : b.1=1
      · exact Or.inl he
      right
      have hd := (hD b hb).1.resolve_left (by omega)
      by_contra! hf
      exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun h => hf h.2.2⟩)
    have hafter : b.2=k ∨ ForwardGood O κ k (b.2+1) := by
      by_cases he : b.2=k
      · exact Or.inl he
      right
      by_contra! hf
      exact (hD b hb).2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun h => hf h.2.1⟩)
    refine charge_run alo hab bhi (allowance_nonneg hs) (by dsimp [κ,ν]; linarith)
      hbefore hafter hn ?_
    intro t ht ho
    have h := (mem_filter.mp (hsub ht)).2
    exact not_and_or.mp (fun he => h ⟨ho,he⟩)
  have hel (b : ℕ × ℕ) : ∃ K : Finset ℕ, b ∈ D.blocks →
      K ⊆ Icc b.1 b.2 ∧ (K=∅ ∨ ∃ x ∈ C.left, ∃ y ∈ C.right, K=Icc x y) ∧
      (K.card : ℝ) ≤ (1+κ+ν) * ((K \ O).card : ℝ) ∧
      (((N ∩ Icc b.1 b.2) \ K).card : ℝ) ≤ κ * (((Icc b.1 b.2 \ K) \ O).card : ℝ) := by
    by_cases hb : b ∈ D.blocks
    · obtain ⟨K, h₁,h₂,h₃,h₄⟩ := hlocal b hb
      exact ⟨K, fun _ => ⟨h₁,h₂,h₃,h₄⟩⟩
    · exact ⟨∅, fun h => (hb h).elim⟩
  choose core hcore using hel
  let K := D.blocks.biUnion core
  have hK : K ⊆ Icc 1 k := by
    intro t ht
    obtain ⟨b,hb,htb⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp ((D.inside b hb).2 ((hcore b hb).1 htb))).1
  have mem_core {b : ℕ × ℕ} (hb : b ∈ D.blocks) {t : ℕ} (ht : t ∈ Icc b.1 b.2) :
      t ∈ K ↔ t ∈ core b := by
    constructor
    · intro h
      obtain ⟨c,hc,htc⟩ := mem_biUnion.mp h
      have he := D.block_unique hb hc ht ((hcore c hc).1 htc)
      simpa [he] using htc
    · exact fun h => mem_biUnion.mpr ⟨b,hb,h⟩
  have htail (T : Finset ℕ) (hT : T ⊆ dirty) :
      ∑ b ∈ D.blocks, (((T ∩ Icc b.1 b.2) \ core b).card : ℝ) =
        ((T \ K).card : ℝ) := by
    have he : (∑ b ∈ D.blocks, ((T ∩ Icc b.1 b.2) \ core b).card) = (T \ K).card := by
      rw [← D.sum_card_inter _ (sdiff_subset.trans hT)]
      apply sum_congr rfl
      intro b hb
      congr 1
      ext t
      simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨⟨ht,htb⟩,hn⟩
        exact ⟨htb,ht,fun hm => hn ((mem_core hb htb).mp hm)⟩
      · rintro ⟨htb,ht,hn⟩
        exact ⟨⟨ht,htb⟩,fun hm => hn ((mem_core hb htb).mpr hm)⟩
    exact_mod_cast he
  have hsumTail : (((N \ K).card : ℕ) : ℝ) ≤ κ * ((W \ K).card : ℝ) := by
    rw [← htail N hnD, ← htail W hwD, mul_sum]
    refine sum_le_sum fun b hb => ?_
    have he : (W ∩ Icc b.1 b.2) \ core b = (Icc b.1 b.2 \ core b) \ O := by
      ext t
      have hh : Icc b.1 b.2 ⊆ Icc 1 k :=
        (D.inside b hb).2.trans (filter_subset _ _)
      simp only [W, mem_sdiff, mem_inter]
      constructor
      · tauto
      · rintro ⟨⟨ht,hn⟩,ho⟩
        exact ⟨⟨⟨hh ht,ho⟩,ht⟩,hn⟩
    rw [he]
    exact (hcore b hb).2.2.2
  have hsumCore : (K.card : ℝ) ≤ (1+κ+ν) * ((K \ O).card : ℝ) := by
    have hdis := D.parts_disjoint Subset.rfl (fun b hb => (hcore b hb).1)
    have hdis' := D.parts_disjoint Subset.rfl
      (fun b hb => sdiff_subset.trans ((hcore b hb).1) :
        ∀ b ∈ D.blocks, core b \ O ⊆ Icc b.1 b.2)
    have he : K \ O = D.blocks.biUnion (fun b => core b \ O) := by
      ext t
      simp only [K, mem_sdiff, mem_biUnion]
      constructor
      · rintro ⟨⟨b,hb,h⟩,ho⟩
        exact ⟨b,hb,h,ho⟩
      · rintro ⟨b,hb,h,ho⟩
        exact ⟨⟨b,hb,h⟩,ho⟩
    rw [he, show K = D.blocks.biUnion core from rfl, card_biUnion hdis, card_biUnion hdis',
      Nat.cast_sum, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun b hb => (hcore b hb).2.2.1
  have hgap := C.gap_correction hK (separation_nonneg hs) (fun b _ => offset_le hs b)
    (by
      intro t ht
      obtain ⟨b,hb,htb⟩ := mem_biUnion.mp ht
      rcases (hcore b hb).2.1 with h | ⟨x,hx,y,hy,he⟩
      · simp [h] at htb
      · refine ⟨x,hx,y,hy,he ▸ htb,fun j hj => ?_⟩
        exact mem_biUnion.mpr ⟨b,hb,he.symm ▸ hj⟩)
  have hoff : (C.gap.card : ℝ) ≤ z * ((Icc 1 k).card : ℝ) := by
    rw [C.gap_count]
    have hh : (∑ b ∈ P.blocks, ((Icc b.1 b.2).card : ℝ)) = ((Icc 1 k).card : ℝ) := by
      have he : (∑ b ∈ P.blocks, (Icc b.1 b.2).card) = (Icc 1 k).card := by
        rw [← P.sum_card_inter _ Subset.rfl]
        apply sum_congr rfl
        intro b hb
        rw [inter_eq_left.mpr (P.inside b hb).2]
      exact_mod_cast he
    rw [← hh, mul_sum]
    exact sum_le_sum fun b _ => offset_le hs b
  have hNinside : N ∩ K ⊆ (K ∩ O) \ C.gap := by
    intro t ht
    have hh := mem_sdiff.mp (hnG (mem_inter.mp ht).1)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ht).2,hh.1⟩,hh.2⟩
  have hcc : ((N ∩ K).card : ℝ) + ((K \ O).card : ℝ) + ((C.gap ∩ K).card : ℝ)
      ≤ (K.card : ℝ) + ((C.gap \ O).card : ℝ) := by
    have ha : ((K ∩ O).card : ℝ) + ((K \ O).card : ℝ) = (K.card : ℝ) :=
      by exact_mod_cast occupied_add_waits K O
    have hb : (((K ∩ O) ∩ C.gap).card : ℝ) + (((K ∩ O) \ C.gap).card : ℝ) =
        ((K ∩ O).card : ℝ) := by exact_mod_cast occupied_add_waits (K ∩ O) C.gap
    have hc : (((C.gap ∩ K) ∩ O).card : ℝ) + (((C.gap ∩ K) \ O).card : ℝ) =
        ((C.gap ∩ K).card : ℝ) := by exact_mod_cast occupied_add_waits (C.gap ∩ K) O
    rw [show ((C.gap ∩ K) ∩ O) = ((K ∩ O) ∩ C.gap) by
      ext t; simp only [mem_inter]; tauto] at hc
    have h₁ : ((N ∩ K).card : ℝ) ≤ (((K ∩ O) \ C.gap).card : ℝ) := by
      exact_mod_cast card_le_card hNinside
    have h₂ : (((C.gap ∩ K) \ O).card : ℝ) ≤ ((C.gap \ O).card : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff_left O inter_subset_left :
        (C.gap ∩ K) \ O ⊆ C.gap \ O)
    linarith only [ha,hb,hc,h₁,h₂]
  have hww : ((W \ K).card : ℝ) + ((K \ O).card : ℝ) = (W.card : ℝ) := by
    have he : W ∩ K = K \ O := by
      ext t
      simp only [W, mem_inter, mem_sdiff]
      constructor
      · tauto
      · rintro ⟨ht,ho⟩
        exact ⟨⟨hK ht,ho⟩,ht⟩
    have hh := occupied_add_waits W K
    rw [he, Nat.add_comm] at hh
    exact_mod_cast hh
  have hnn : ((N \ K).card : ℝ) + ((N ∩ K).card : ℝ) = (N.card : ℝ) := by
    rw [add_comm]
    exact_mod_cast occupied_add_waits N K
  have hcost := C.cut_count F B
  have counts : ((∑ b ∈ P.blocks, cutCost (F ∩ Icc b.1 b.2)
        (B ∩ Icc b.1 b.2) (offset s b) (C.cut b)) : ℝ) +
        (N.card : ℝ) + ((C.gap ∩ O).card : ℝ) = (O.card : ℝ) := by
    have hf : C.left ∩ F ⊆ C.left ∩ O := by
      intro t ht
      exact mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_forwardSlots.mp (mem_inter.mp ht).2).1⟩
    have hb : C.right ∩ B ⊆ C.right ∩ O := by
      intro t ht
      exact mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_backwardSlots.mp (mem_inter.mp ht).2).1⟩
    have h₁ := card_sdiff_add_card_eq_card hf
    have h₂ := card_sdiff_add_card_eq_card hb
    rw [show (C.left ∩ O) \ (C.left ∩ F) = (C.left ∩ O) \ F by
      ext t; simp only [mem_sdiff, mem_inter]; tauto] at h₁
    rw [show (C.right ∩ O) \ (C.right ∩ B) = (C.right ∩ O) \ B by
      ext t; simp only [mem_sdiff, mem_inter]; tauto] at h₂
    have h₃ : N.card = (((C.left ∩ O) \ F).card + ((C.right ∩ O) \ B).card) :=
      card_union_of_disjoint (C.left_right_disjoint.mono
        (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left))
    have hh := C.three_counts O hO
    exact_mod_cast (show (∑ b ∈ P.blocks, cutCost (F ∩ Icc b.1 b.2)
        (B ∩ Icc b.1 b.2) (offset s b) (C.cut b)) + N.card + (C.gap ∩ O).card = O.card by
      omega)
  have hg : ((C.gap ∩ O).card : ℝ) + ((C.gap \ O).card : ℝ) = (C.gap.card : ℝ) :=
    by exact_mod_cast occupied_add_waits C.gap O
  have hw : (O.card : ℝ) + (W.card : ℝ) = ((Icc 1 k).card : ℝ) := by
    have hh := occupied_add_waits (Icc 1 k) O
    rw [inter_eq_right.mpr hO] at hh
    exact_mod_cast hh
  have hκν : 1+κ+ν=2/s := by
    dsimp [κ,ν]
    rw [div_eq_mul_inv]
    ring
  let η := (1-z)*(1+κ+ν)-1
  have hle : κ ≤ η := by
    dsimp only [η, z]
    rw [hκν]
    exact forward_allowance_le hs
  have hzη : z+η = (1-z)*deficitCoefficient s := by
    dsimp only [η, deficitCoefficient]
    rw [hκν]
    ring
  have hfloat := mul_le_mul_of_nonneg_left hsumCore (sub_nonneg.mpr (separation_lt_one hs).le)
  have hfloat' := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg ((W \ K).card) : (0 : ℝ) ≤ _)
  change z * (K.card : ℝ) - ((C.gap ∩ K).card : ℝ) ≤
      z * ((Icc 1 k).card : ℝ) - (C.gap.card : ℝ) at hgap
  change (1-z) * ((O.card : ℝ) - deficitCoefficient s * (W.card : ℝ)) ≤
      ∑ b ∈ P.blocks, (cutCost (F ∩ Icc b.1 b.2)
        (B ∩ Icc b.1 b.2) (offset s b) (C.cut b) : ℝ)
  rw [mul_sub, ← mul_assoc, ← hzη]
  change (1-z) * (K.card : ℝ) ≤
    (1-z) * ((1+κ+ν) * ((K \ O).card : ℝ)) at hfloat
  have ha : (1-z) * ((1+κ+ν) * ((K \ O).card : ℝ)) =
      (η+1)*((K \ O).card : ℝ) := by dsimp [η]; ring
  rw [ha] at hfloat
  have hE := congrArg (fun t : ℝ => η*t) hww
  have hZ := congrArg (fun t : ℝ => z*t) hw
  linarith only [hsumTail,hgap,hcc,hnn,counts,hg,hfloat,hfloat',hE,hZ]

/-- The number of matched pairs in a row, with the deficit charged to its waits. -/
theorem row_matching {k : ℕ} (P : SlotPartition (Icc 1 k)) {s : ℝ}
    (hs : Admissible s) (O : Finset ℕ) (hO : O ⊆ Icc 1 k) :
    ∃ S : Finset (ℕ × ℕ),
      Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) ∧
      (∀ p ∈ S, p.1 ∈ forwardSlots k O s ∧ p.2 ∈ backwardSlots O s ∧
        ∃ b ∈ P.blocks, p.1 ∈ Icc b.1 b.2 ∧ p.2 ∈ Icc b.1 b.2 ∧ p.1+offset s b ≤ p.2) ∧
      (1-separation s) * ((O.card : ℝ) - deficitCoefficient s * (((Icc 1 k) \ O).card : ℝ))
        ≤ (S.card : ℝ) := by
  classical
  let F (b : ℕ × ℕ) := forwardSlots k O s ∩ Icc b.1 b.2
  let B (b : ℕ × ℕ) := backwardSlots O s ∩ Icc b.1 b.2
  have hw (b : ℕ × ℕ) : ∃ t, ∃ S : Finset (ℕ × ℕ), b ∈ P.blocks →
      (b.1 ≤ t ∧ t+offset s b ≤ b.2+1) ∧
      S.card = cutCost (F b) (B b) (offset s b) t ∧
      Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) ∧
      ∀ p ∈ S, p.1 ∈ F b ∧ p.2 ∈ B b ∧ p.1+offset s b ≤ p.2 := by
    by_cases hb : b ∈ P.blocks
    · have ho := offset_le_span hs b
      have hle := (P.inside _ hb).1
      obtain ⟨t,ht,ht',S,hcard,h₁,h₂,hp⟩ :=
        matching_at_cut (F b) (B b) (a := b.1) (b := b.2) (g := offset s b)
          (by omega) inter_subset_right inter_subset_right (by omega)
      exact ⟨t,S,fun _ => ⟨⟨ht,ht'⟩,hcard,h₁,h₂,hp⟩⟩
    · exact ⟨0,∅,fun h => (hb h).elim⟩
  choose t M hm using hw
  let C : BlockCuts P s := ⟨t, fun b hb => (hm b hb).1⟩
  let S := P.blocks.biUnion M
  have pair_prop {b p : ℕ × ℕ} (hb : b ∈ P.blocks) (hp : p ∈ M b) :=
    (hm b hb).2.2.2.2 p hp
  have getBlock {a b p q : ℕ × ℕ} (ha : a ∈ P.blocks) (hb : b ∈ P.blocks)
      (hp : p ∈ M a) (hq : q ∈ M b) : p.1 = q.1 ∨ p.2 = q.2 → a = b := by
    intro h
    rcases h with h | h
    · exact P.block_unique ha hb (mem_inter.mp (pair_prop ha hp).1).2
          (h.symm ▸ (mem_inter.mp (pair_prop hb hq).1).2)
    · exact P.block_unique ha hb (mem_inter.mp (pair_prop ha hp).2.1).2
          (h.symm ▸ (mem_inter.mp (pair_prop hb hq).2.1).2)
  have hdis : (P.blocks : Set (ℕ × ℕ)).PairwiseDisjoint M := by
    intro a ha b hb h
    change Disjoint (M a) (M b)
    rw [disjoint_left]
    intro p hp hq
    exact h (getBlock ha hb hp hq (Or.inl rfl))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
    obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp hq
    have e := getBlock ha hb hpa hqb (Or.inl he)
    subst b
    exact (hm a ha).2.2.1 hpa hqb he
  · intro p hp q hq he
    obtain ⟨a,ha,hpa⟩ := mem_biUnion.mp hp
    obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp hq
    have e := getBlock ha hb hpa hqb (Or.inr he)
    subst b
    exact (hm a ha).2.2.2.1 hpa hqb he
  · intro p hp
    obtain ⟨b,hb,hpb⟩ := mem_biUnion.mp hp
    obtain ⟨hf,hb',hc⟩ := pair_prop hb hpb
    exact ⟨(mem_inter.mp hf).1,(mem_inter.mp hb').1,b,hb,(mem_inter.mp hf).2,(mem_inter.mp hb').2,hc⟩
  · have he : S.card = ∑ b ∈ P.blocks, cutCost (F b) (B b) (offset s b) (C.cut b) := by
      rw [card_biUnion hdis]
      exact sum_congr rfl fun b hb => (hm b hb).2.1
    rw [he, Nat.cast_sum]
    exact cut_deficit hs C O hO

end Green88.MatchedComparison
