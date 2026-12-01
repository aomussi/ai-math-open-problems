module

public import Green88.DensityIntervals

@[expose] public section

namespace Green88.MatchedComparison

open Finset DensityIntervals

set_option maxHeartbeats 1000000 in
/-- The counted failures outside a central interval can use disjoint groups
of waits. Inside that interval, witnesses in both directions stay inside. -/
theorem charge_run {k a b : ℕ} {O L R N : Finset ℕ} {κ ν : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k)
    (hν : 0 ≤ ν) (hκν : ν ≤ κ)
    (hleft : a=1 ∨ BackwardGood O ν (a-1))
    (hright : b=k ∨ ForwardGood O κ k (b+1))
    (hN : ∀ t ∈ N, t ∈ O ∧
      ((t ∈ L ∧ ¬ForwardGood O κ k t) ∨ (t ∈ R ∧ ¬BackwardGood O ν t)))
    (hdirty : ∀ t ∈ Icc a b, t ∈ O → ¬ForwardGood O κ k t ∨ ¬BackwardGood O ν t) :
    ∃ C ⊆ Icc a b,
      (C=∅ ∨ ∃ x ∈ L, ∃ y ∈ R, C=Icc x y) ∧
      (C.card : ℝ) ≤ (1+κ+ν) * ((C \ O).card : ℝ) ∧
      (((N ∩ Icc a b) \ C).card : ℝ) ≤ κ * (((Icc a b \ C) \ O).card : ℝ) := by
  classical
  let F := (N ∩ Icc a b).filter (fun t => ¬ForwardGood O κ k t ∧ BackwardGood O ν t)
  let B := (N ∩ Icc a b).filter (fun t => ¬BackwardGood O ν t ∧ ForwardGood O κ k t)
  let x := if hf : F.Nonempty then F.min' hf else b+1
  let y := if hB : B.Nonempty then B.max' hB else a-1
  let r := max x (y+1)
  let C := Ico x r
  let I := Ico a x
  let J := Icc r b
  have hxm (h : F.Nonempty) : x ∈ F := by simpa [x, h] using min'_mem F h
  have hym (h : B.Nonempty) : y ∈ B := by simpa [y, h] using max'_mem B h
  have hF (t : ℕ) (ht : t ∈ F) : x ≤ t := by
    have hn : F.Nonempty := ⟨t, ht⟩
    simpa only [x, dite_eq_left hn] using min'_le F t ht
  have hB (t : ℕ) (ht : t ∈ B) : t ≤ y := by
    have hn : B.Nonempty := ⟨t, ht⟩
    simpa only [y, dite_eq_left hn] using le_max' B t ht
  have hxBounds : a ≤ x ∧ x ≤ b+1 := by
    by_cases he : F.Nonempty
    · have h := mem_Icc.mp (mem_inter.mp (mem_filter.mp (hxm he)).1).2
      omega
    · simp [x, he, hab.trans (Nat.le_succ b)]
  have hyBound : y ≤ b := by
    by_cases he : B.Nonempty
    · exact (mem_Icc.mp (mem_inter.mp (mem_filter.mp (hym he)).1).2).2
    · simp [y, he, show a-1 ≤ b by omega]
  have hxr : x ≤ r := le_max_left _ _
  have hrb : r ≤ b+1 := max_le hxBounds.2 (by omega)
  have hyr : y < r := (Nat.lt_succ_self y).trans_le (le_max_right _ _)
  have hc : C ⊆ Icc a b := by
    intro t ht
    have ht' := mem_Ico.mp ht
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcases : C = ∅ ∨ ∃ x ∈ L, ∃ y ∈ R, C=Icc x y := by
    by_cases he : x < r
    · have hy : x ≤ y := by
        dsimp [r] at he
        omega
      have hf : F.Nonempty := by
        by_contra h
        have e : x = b+1 := dite_eq_right h
        omega
      have hbb : B.Nonempty := by
        by_contra h
        have e : y = a-1 := dite_eq_right h
        omega
      obtain ⟨hxN, _, hxGood⟩ := mem_filter.mp (hxm hf)
      obtain ⟨hyN, _, hyGood⟩ := mem_filter.mp (hym hbb)
      have hxL : x ∈ L := by
        rcases (hN x (mem_inter.mp hxN).1).2 with hl | hz
        · exact hl.1
        · exact (hz.2 hxGood).elim
      have hyR : y ∈ R := by
        rcases (hN y (mem_inter.mp hyN).1).2 with hz | hr
        · exact (hz.2 hyGood).elim
        · exact hr.1
      right
      refine ⟨x, hxL, y, hyR, ?_⟩
      ext t
      simp only [C, r, mem_Ico, mem_Icc]
      omega
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := mem_Ico.mp ht
      omega
  have hsize : (C.card : ℝ) ≤ (1+κ+ν) * ((C \ O).card : ℝ) := by
    by_cases he : x < r
    · have hy : x ≤ y := by dsimp [r] at he; omega
      have hf : F.Nonempty := by
        by_contra h
        have e : x = b+1 := dite_eq_right h
        omega
      have hbb : B.Nonempty := by
        by_contra h
        have e : y = a-1 := dite_eq_right h
        omega
      have hxGood := (mem_filter.mp (hxm hf)).2.2
      have hyGood := (mem_filter.mp (hym hbb)).2.2
      have hxy : x < y := by
        refine lt_of_le_of_ne hy (fun e => ?_)
        exact (mem_filter.mp (hxm hf)).2.1 (e.symm ▸ hyGood)
      have hC : C = Icc x y := by
        ext t
        simp only [C, r, mem_Ico, mem_Icc]
        omega
      let BF := (C ∩ O).filter (fun t => ¬ForwardGood O κ k t)
      let BB := (C ∩ O).filter (fun t => ¬BackwardGood O ν t)
      have hbf : (BF.card : ℝ) ≤ κ * ((C \ O).card : ℝ) := by
        apply forward_budget (hν.trans hκν) BF C (filter_subset _ _)
        intro t ht
        obtain ⟨htC, hbad⟩ := mem_filter.mp ht
        have htr : t ∈ Icc x y := hC ▸ (mem_inter.mp htC).1
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp htr
        have hlt : t < y := lt_of_le_of_ne hhi (fun e => hbad (e.symm ▸ hyGood))
        have hy1 : y-1+1 = y := by omega
        obtain ⟨u, htu, hu, hf⟩ :=
          forward_witness (b := y-1) (by omega) (by omega : y-1 ≤ k)
            (Or.inr (hy1.symm ▸ hyGood)) hbad
        refine ⟨u, htu, ?_, hf⟩
        rw [hC]
        exact Icc_subset_Icc hlo (by omega)
      have hbb' : (BB.card : ℝ) ≤ ν * ((C \ O).card : ℝ) := by
        apply backward_budget O hν BB C (filter_subset _ _)
        intro t ht
        obtain ⟨htC, hbad⟩ := mem_filter.mp ht
        have htr : t ∈ Icc x y := hC ▸ (mem_inter.mp htC).1
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp htr
        have hlt : x < t := lt_of_le_of_ne hlo (fun e => hbad (e ▸ hxGood))
        obtain ⟨l, hl, hlt', hf⟩ := backward_witness (a := x+1)
          (by omega) (by omega) (Or.inr (by simpa using hxGood)) hbad
        refine ⟨l, hlt', ?_, hf⟩
        rw [hC]
        exact Icc_subset_Icc (by omega) hhi
      have hsub : C ∩ O ⊆ BF ∪ BB := by
        intro t ht
        have ht' := mem_inter.mp ht
        rcases hdirty t (hc ht'.1) ht'.2 with hf | hb
        · exact mem_union_left _ (mem_filter.mpr ⟨ht, hf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, hb⟩)
      have hcc : ((C ∩ O).card : ℝ) ≤ (BF.card : ℝ)+(BB.card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le BF BB)
      have hsplit : ((C ∩ O).card : ℝ) + ((C \ O).card : ℝ) = (C.card : ℝ) := by
        exact_mod_cast occupied_add_waits C O
      linarith only [hbf, hbb', hcc, hsplit]
    · have hzero : C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have ht' := mem_Ico.mp ht
        omega
      simp [hzero]
  have hleftCharge : ((N ∩ I).card : ℝ) ≤ ν * ((I \ O).card : ℝ) := by
    apply backward_budget O hν (N ∩ I) I
    · intro t ht
      have ht' := mem_inter.mp ht
      exact mem_inter.mpr ⟨ht'.2, (hN t ht'.1).1⟩
    · intro t ht
      obtain ⟨htN, htI⟩ := mem_inter.mp ht
      obtain ⟨hat, htx⟩ := mem_Ico.mp htI
      have htD : t ∈ Icc a b := mem_Icc.mpr ⟨hat, by omega⟩
      have hbad : ¬BackwardGood O ν t := by
        intro hg
        have hf : ¬ ForwardGood O κ k t := by
          rcases (hN t htN).2 with h | h
          · exact h.2
          · exact (h.2 hg).elim
        have h := hF t (mem_filter.mpr ⟨mem_inter.mpr ⟨htN,htD⟩, hf, hg⟩)
        omega
      obtain ⟨l, hla, hlt, hquiet⟩ := backward_witness hat ha hleft hbad
      refine ⟨l, hlt, ?_, hquiet⟩
      intro j hj
      have hj' := mem_Icc.mp hj
      exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hrightCharge : ((N ∩ J).card : ℝ) ≤ κ * ((J \ O).card : ℝ) := by
    apply forward_budget (hν.trans hκν) (N ∩ J) J
    · intro t ht
      have ht' := mem_inter.mp ht
      exact mem_inter.mpr ⟨ht'.2, (hN t ht'.1).1⟩
    · intro t ht
      obtain ⟨htN, htJ⟩ := mem_inter.mp ht
      obtain ⟨hrt, htb⟩ := mem_Icc.mp htJ
      have htD : t ∈ Icc a b := mem_Icc.mpr ⟨by omega, htb⟩
      have hbad : ¬ForwardGood O κ k t := by
        intro hg
        have hb' : ¬BackwardGood O ν t := by
          rcases (hN t htN).2 with h | h
          · exact (h.2 hg).elim
          · exact h.2
        have h := hB t (mem_filter.mpr ⟨mem_inter.mpr ⟨htN,htD⟩, hb', hg⟩)
        omega
      obtain ⟨u, htu, hub, hquiet⟩ := forward_witness htb hb hright hbad
      exact ⟨u, htu, Icc_subset_Icc hrt hub, hquiet⟩
  have hu : Icc a b \ C = I ∪ J := by
    ext t
    simp only [I, J, C, mem_sdiff, mem_Icc, mem_union, mem_Ico]
    omega
  have hNparts : (N ∩ Icc a b) \ C = (N ∩ I) ∪ (N ∩ J) := by
    have ha : (N ∩ Icc a b) \ C = N ∩ (Icc a b \ C) := by
      ext t
      simp only [mem_inter,mem_sdiff]
      exact and_assoc
    rw [ha, hu]
    ext t
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hn,h | h⟩
      · exact Or.inl ⟨hn,h⟩
      · exact Or.inr ⟨hn,h⟩
    · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
      · exact ⟨hn,Or.inl h⟩
      · exact ⟨hn,Or.inr h⟩
  have hWparts : (Icc a b \ C) \ O = (I \ O) ∪ (J \ O) := by
    rw [hu]
    ext t
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h,hno⟩
      · exact Or.inl ⟨h,hno⟩
      · exact Or.inr ⟨h,hno⟩
    · rintro (⟨h,hno⟩ | ⟨h,hno⟩)
      · exact ⟨Or.inl h,hno⟩
      · exact ⟨Or.inr h,hno⟩
  have hd : Disjoint I J := by
    rw [disjoint_left]
    intro t ht ht'
    have h₁ := (mem_Ico.mp ht).2
    have h₂ := (mem_Icc.mp ht').1
    omega
  have hWs : ((((Icc a b \ C) \ O).card : ℕ) : ℝ) =
      ((I \ O).card : ℝ) + ((J \ O).card : ℝ) := by
    rw [hWparts, card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset), Nat.cast_add]
  have hNs : ((((N ∩ Icc a b) \ C).card : ℕ) : ℝ) ≤
      ((N ∩ I).card : ℝ) + ((N ∩ J).card : ℝ) := by
    rw [hNparts, ← Nat.cast_add]
    exact_mod_cast card_union_le (N ∩ I) (N ∩ J)
  refine ⟨C, hc, hcases, hsize, ?_⟩
  rw [hWs, mul_add]
  have hc' := mul_le_mul_of_nonneg_right hκν
    (Nat.cast_nonneg ((I \ O).card) : (0 : ℝ) ≤ ((I \ O).card : ℝ))
  linarith only [hNs, hleftCharge, hrightCharge, hc']

end Green88.MatchedComparison
