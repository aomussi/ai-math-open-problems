module

public import Green88.ScaleWeights
public import Green88.VariablePathPacking
public import Green88.PathSweep

@[expose] public section

namespace Green88.MatchedComparison

noncomputable def cappedWeight (B : ℝ) (j w : ℕ) : ℝ :=
  if w ≤ j then clippedWeight B ((j : ℝ)/(w : ℝ)) else 0

theorem capped_nonneg (B : ℝ) (j w : ℕ) : 0 ≤ cappedWeight B j w := by
  unfold cappedWeight
  split
  · exact clipped_nonneg _ _
  · exact le_rfl

theorem pathWeight_as_div (B : ℝ) (j w : ℕ) :
    pathWeight B j w = cappedWeight B j w / (j : ℝ) := by
  unfold pathWeight cappedWeight
  split <;> simp

end Green88.MatchedComparison

namespace Green88.ColoredTournament.Sweep

open DirectedPath Finset MatchedComparison
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {T : ColoredTournament V}
variable {a b c N : ℕ} {S : Finset V} (W : Sweep T a b c N S)

noncomputable def mass (B : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ W.paths, (p.2.length : ℝ)*cappedWeight B j (p.level a b)

set_option maxHeartbeats 1000000 in
theorem mass_le {j : ℕ} (hj : j ≤ N) (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : Admissible s) :
    W.mass (deficitCoefficient s) j ≤ 2 * gridCoefficient s *
      (boxMaximum (sweepCaps a b c j) : ℝ) := by
  classical
  let B := deficitCoefficient s
  let n := sweepCaps a b c j
  let f (p : RemovedPath V) := cappedWeight B j (p.level a b)
  let term (p : RemovedPath V) := (p.2.length : ℝ)*f p
  let F (i : Fin 3) := W.paths.filter (fun p => p.1=i ∧ 0 < f p)
  obtain ⟨U,hU,hcap,hres⟩ := W.residual j hj
  have hone (i : Fin 3) (hi : i=0 ∨ i=1) :
      (∑ p ∈ F i, term p) ≤ gridCoefficient s * (boxMaximum n : ℝ) := by
    let D := (F i).image Prod.snd
    have hv (p : RemovedPath V) (hp : p ∈ F i) : p.level a b ≤ j := by
      have hh := (mem_filter.mp hp).2.2
      by_contra! h
      simp [f,cappedWeight,not_le.mpr h] at hh
    have hvalid (p : List V) (hp : p ∈ D) : DirectedPath (T.avoid i) p ∧ p.toFinset ⊆ U := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have hh := mem_filter.mp hq
      have he := (W.valid q hh.1).2.1
      rw [hh.2.1] at he
      exact ⟨he,hres q hh.1 (hv q hq)⟩
    have hdis : (D : Set (List V)).PairwiseDisjoint List.toFinset := by
      intro x hx y hy hne
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      exact W.disjoint (mem_filter.mp hp).1 (mem_filter.mp hq).1 (fun he => hne (congrArg Prod.snd he))
    have hinj : Set.InjOn Prod.snd (↑(F i) : Set (RemovedPath V)) := by
      intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm) he
    have hpack := T.pack_disjoint_paths n i U hcap D hvalid hdis hs
    rw [Nat.cast_sum,Nat.cast_sum,sum_image hinj,sum_image hinj] at hpack
    let deficit (p : RemovedPath V) : ℝ := ((n i-p.2.length : ℕ) : ℝ)
    have ht (p : RemovedPath V) (hp : p ∈ F i) :
        term p ≤ (p.2.length : ℝ) - B*deficit p := by
      let d := if i=0 then a else b
      have hd : 0 < d := by dsimp [d]; split <;> assumption
      have hm := mem_filter.mp hp
      have hEq : p.level a b = p.2.length*d := by simp [RemovedPath.level,hm.2.1,d]
      have hcapEq : n i = j/d := by rcases hi with rfl | rfl <;> simp [n,sweepCaps,d]
      have hp' := hvalid _ (mem_image_of_mem Prod.snd hp)
      have hℓ : p.2.length ≤ n i := hcap i _ hp'.1 (fun x hx => hp'.2 (List.mem_toFinset.mpr hx))
      have hℓpos : 0 < p.2.length := by
        have hh := (W.valid p hm.1).2.2.2.1
        rw [hEq] at hh
        exact Nat.pos_of_mul_pos_right hh
      have nreal : (n i : ℝ) ≤ (j : ℝ)/(d : ℝ) := by
        rw [hcapEq]
        apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
        exact_mod_cast Nat.div_mul_le_self j d
      have hprod : (p.2.length : ℝ)*((j : ℝ)/(p.level a b : ℝ))=(j : ℝ)/(d : ℝ) := by
        have h₁ : (p.2.length : ℝ) ≠ 0 := by exact_mod_cast hℓpos.ne'
        have h₂ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        rw [hEq,Nat.cast_mul]
        field_simp [h₁,h₂]
      have hdef : deficit p ≤ (p.2.length : ℝ)*((j : ℝ)/(p.level a b : ℝ)-1) := by
        dsimp only [deficit]
        rw [Nat.cast_sub hℓ,mul_sub,hprod,mul_one]
        exact sub_le_sub_right nreal _
      have hfc : f p = clippedWeight B ((j : ℝ)/(p.level a b : ℝ)) := by
        simp [f,cappedWeight,hv p hp]
      have hclip : 0 ≤ 1-B*((j : ℝ)/(p.level a b : ℝ)-1) := by
        by_contra! h
        have hh := hm.2.2
        rw [hfc,clippedWeight,max_eq_left h.le] at hh
        exact (lt_irrefl _ hh)
      rw [show term p = (p.2.length : ℝ)*f p from rfl, hfc,clippedWeight,max_eq_right hclip]
      have hh := mul_le_mul_of_nonneg_left hdef (deficitCoefficient_pos hs).le
      nlinarith only [hh]
    have hm := sum_le_sum ht
    rw [sum_sub_distrib, ← mul_sum] at hm
    change _ ≤ gridCoefficient s * (boxMaximum n : ℝ) +
      B*(∑ p ∈ F i, deficit p) at hpack
    linarith only [hm,hpack]
  have hsum : W.mass B j = (∑ p ∈ F 0, term p)+(∑ p ∈ F 1, term p) := by
    dsimp only [mass,F]
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    change term p = (if p.1=0 ∧ 0 < f p then term p else 0) +
      (if p.1=1 ∧ 0 < f p then term p else 0)
    have he := (W.valid p hp).1
    by_cases hpos : 0 < f p
    · rcases he with h | h
      · simp [h,hpos]
      · simp [h,hpos]
    · have hf : f p = 0 := le_antisymm (not_lt.mp hpos) (capped_nonneg _ _ _)
      simp [term,hpos,hf]
  rw [hsum]
  have h0 := hone 0 (Or.inl rfl)
  have h1 := hone 1 (Or.inr rfl)
  change _ ≤ 2 * gridCoefficient s * (boxMaximum n : ℝ)
  linarith only [h0,h1]

set_option maxHeartbeats 1000000 in
theorem tail_mass_le (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) {j : ℕ} (hj : N ≤ j) :
    let t := clippedWeight (deficitCoefficient baseParam) ((j : ℝ)/(N : ℝ))
    W.mass (deficitCoefficient baseParam) j ≤
      2*gridCoefficient (baseParam*t)*(boxMaximum (sweepCaps a b c N) : ℝ)*t := by
  classical
  let B := deficitCoefficient baseParam
  let t := clippedWeight B ((j : ℝ)/(N : ℝ))
  have hjr : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : t ≤ 1 := by
    rw [← clipped_one (B := B)]
    exact clipped_antitone base_deficit_pos.le ((le_div_iff₀ hNr).mpr (by simpa using hjr))
  have hn : 0 ≤ t := clipped_nonneg _ _
  change W.mass B j ≤ 2*gridCoefficient (baseParam*t)*(boxMaximum (sweepCaps a b c N) : ℝ)*t
  by_cases hz : t = 0
  · rw [hz,mul_zero,mass]
    apply sum_nonpos
    intro p hp
    have hlev := (W.valid p hp).2.2.2.2
    have hpos : (0 : ℝ) < (p.level a b : ℝ) := by exact_mod_cast (W.valid p hp).2.2.2.1
    have hge : (p.level a b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlev
    have hq := div_le_div_of_nonneg_left (Nat.cast_nonneg j : (0 : ℝ) ≤ _) hpos hge
    have hw := clipped_antitone base_deficit_pos.le hq
    change clippedWeight B ((j : ℝ)/(p.level a b : ℝ)) ≤ t at hw
    rw [hz] at hw
    have he := le_antisymm hw (clipped_nonneg _ _)
    simp [cappedWeight,hlev.trans hj,he]
  · have htp := lt_of_le_of_ne hn (Ne.symm hz)
    have hs' : Admissible (baseParam*t) := base_admissible.smaller (mul_pos base_admissible.1 htp)
      (by simpa using mul_le_mul_of_nonneg_left hle base_admissible.1.le)
    have he : W.mass B j = t*W.mass (deficitCoefficient (baseParam*t)) N := by
      rw [mass,mass,mul_sum]
      apply sum_congr rfl
      intro p hp
      let w := p.level a b
      have hlev : w ≤ N := (W.valid p hp).2.2.2.2
      have hw : 0 < w := (W.valid p hp).2.2.2.1
      have hwp : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      have hf := clipped_rescale (x := (j : ℝ)/N) (w := (w : ℝ)/N) (div_pos hwp hNr) htp
      have h₁ : ((j : ℝ)/(N : ℝ))/((w : ℝ)/(N : ℝ))=(j : ℝ)/(w : ℝ) := by
        field_simp [hNr.ne',hwp.ne']
      have h₂ : (1 : ℝ)/((w : ℝ)/(N : ℝ))=(N : ℝ)/(w : ℝ) := by simp [div_eq_mul_inv]
      dsimp only at hf
      rw [h₁,h₂] at hf
      change (p.2.length : ℝ)*cappedWeight B j w =
        t*((p.2.length : ℝ)*cappedWeight (deficitCoefficient (baseParam*t)) N w)
      simp only [cappedWeight,ite_eq_left hlev,ite_eq_left (hlev.trans hj)]
      rw [hf]
      ring
    rw [he,mul_comm t (W.mass (deficitCoefficient (baseParam*t)) N)]
    exact mul_le_mul_of_nonneg_right (W.mass_le (j := N) le_rfl ha hb hs') hn

end Green88.ColoredTournament.Sweep
