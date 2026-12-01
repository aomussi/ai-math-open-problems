module

public import Green88.ConstantComparison
public import Green88.HarmonicScale
public import Green88.SweepWeights

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath MatchedComparison
open scoped BigOperators

private theorem initial_caps (n : Fin 3 → ℕ) (ha : 0 < n 0) (hb : 0 < n 1) :
    sweepCaps (scaleFactor*n 1) (scaleFactor*n 0) (n 2) (scaleNode (n 0*n 1) 0) = n := by
  have hfactor : 0 < scaleFactor := by decide
  funext i
  fin_cases i
  · change scaleNode (n 0*n 1) 0 / (scaleFactor*n 1) = n 0
    rw [scaleNode_zero, show scaleFactor*(n 0*n 1) = n 0*(scaleFactor*n 1) by ring,
      Nat.mul_div_cancel _ (Nat.mul_pos hfactor hb)]
  · change scaleNode (n 0*n 1) 0 / (scaleFactor*n 0) = n 1
    rw [scaleNode_zero, show scaleFactor*(n 0*n 1) = n 1*(scaleFactor*n 0) by ring,
      Nat.mul_div_cancel _ (Nat.mul_pos hfactor ha)]
  · rfl

set_option maxHeartbeats 1000000 in
private theorem comparison_from_sweep {V : Type*} [DecidableEq V] {T : ColoredTournament V}
    {n : Fin 3 → ℕ} {S : Finset V} (h₀ : 0 < n 0) (h₁ : 0 < n 1)
    (W : Sweep T (scaleFactor*n 1) (scaleFactor*n 0) (n 2) (scaleNode (n 0*n 1) 0) S) :
    S.card ≤ 364 * boxMaximum n := by
  classical
  let m := n 0*n 1
  let a := scaleFactor*n 1
  let b := scaleFactor*n 0
  let c := n 2
  let N := scaleNode m 0
  let last := scaleNode m samples
  let A := gridCoefficient baseParam
  let B := deficitCoefficient baseParam
  let weight (j : ℕ) := W.mass B j / (j : ℝ)
  have hm : 0 < m := Nat.mul_pos h₀ h₁
  have hfactor : 0 < scaleFactor := by decide
  have ha : 0 < a := Nat.mul_pos hfactor h₁
  have hb : 0 < b := Nat.mul_pos hfactor h₀
  have hN : 0 < N := scaleNode_pos hm 0
  have hNlast : N ≤ last := scaleNode_mono m (Nat.zero_le _)
  have hn : sweepCaps a b c N = n := initial_caps n h₀ h₁
  have hmass : lowerWeight * (S.card : ℝ) ≤ ∑ j ∈ Ico 1 (last+1), weight j := by
    have he : (∑ j ∈ Ico 1 (last+1), weight j) =
        ∑ p ∈ W.paths, ((p.2.length : ℝ) *
          ∑ j ∈ Ico 1 (last+1), pathWeight B j (p.level a b)) := by
      simp only [weight,Sweep.mass,sum_div,mul_div_assoc,← pathWeight_as_div]
      rw [sum_comm]
      simp only [mul_sum,a,b]
    rw [he,← W.total_length, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun p hp => ?_
    let v := p.2.length*(if p.1=0 then n 1 else n 0)
    have hv : p.level a b = scaleNode v 0 := by
      rw [RemovedPath.level,scaleNode_zero]
      simp only [a,b,v]
      split <;> ring
    have hbound := (W.valid p hp).2.2.2
    change 0 < p.level a b ∧ p.level a b ≤ N at hbound
    rw [hv,scaleNode_zero] at hbound
    have hvpos := Nat.pos_of_mul_pos_left hbound.1
    have hvle : v ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ hfactor
      simpa only [N,scaleNode_zero] using hbound.2
    rw [hv,mul_comm lowerWeight]
    exact mul_le_mul_of_nonneg_left (lower_path_weight hvpos hvle) (Nat.cast_nonneg _)
  have head : (∑ j ∈ Ico 1 (N+1), weight j) ≤ 2*A*(boxMaximum n : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Ico 1 (N+1), 2*A*((boxMaximum (sweepCaps a b c j) : ℝ)/(j : ℝ)) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
        have he := W.mass_le hj' ha hb base_admissible
        simpa only [weight,A,B,mul_div_assoc] using
          div_le_div_of_nonneg_right he (Nat.cast_nonneg j : (0 : ℝ) ≤ _)
      _ ≤ _ := by
        rw [← mul_sum]
        have he := grid_harmonic_bound (c := c) ha hb N
        rw [hn] at he
        exact mul_le_mul_of_nonneg_left he
          (mul_nonneg (by norm_num) (gridCoefficient_nonneg base_admissible.2.1))
  have tail : (∑ j ∈ Ico (N+1) (last+1), weight j) ≤ 2*(boxMaximum n : ℝ)*upperWeight := by
    let t (j : ℕ) := clippedWeight B ((j : ℝ)/(N : ℝ))
    calc
      _ ≤ ∑ j ∈ Ico (N+1) (last+1), 2*(boxMaximum n : ℝ) *
          (gridCoefficient (baseParam*t j)*(t j/(j : ℝ))) := by
        refine sum_le_sum fun j hj => ?_
        have hJ : N ≤ j := (Nat.le_succ _).trans (mem_Ico.mp hj).1
        have hh := W.tail_mass_le ha hb hN hJ
        change W.mass B j ≤
          2*gridCoefficient (baseParam*t j)*(boxMaximum (sweepCaps a b c N) : ℝ)*t j at hh
        rw [hn] at hh
        exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg j)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (upper_tail_weight hm) (by positivity)
  have hh : lowerWeight * (S.card : ℝ) ≤ 2*(A+upperWeight)*(boxMaximum n : ℝ) := by
    rw [← sum_Ico_consecutive weight (Nat.succ_le_succ (Nat.zero_le N)) (Nat.succ_le_succ hNlast)]
      at hmass
    nlinarith only [hmass,head,tail]
  have he := hh.trans
    (mul_le_mul_of_nonneg_right certified_coefficient
      (Nat.cast_nonneg (boxMaximum n) : (0 : ℝ) ≤ _))
  have hc : (S.card : ℝ) ≤ 364*(boxMaximum n : ℝ) := by
    apply le_of_mul_le_mul_left _ lowerWeight_pos
    exact he.trans_eq (by ring)
  exact_mod_cast hc

/-- The comparison with coefficient 364, including separate path caps. -/
theorem constant_rectangular_cap_364 {V : Type*} [Fintype V]
    (T : ColoredTournament V) (n : Fin 3 → ℕ)
    (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    Fintype.card V ≤ 364 * boxMaximum n := by
  classical
  let S : Finset V := univ
  have heb (i : Fin 3) : PathBoundOn (T.avoid i) S (n i) := fun p h _ => hb i p h
  have empty (i : Fin 3) (h : n i = 0) : Fintype.card V = 0 := by
    have he := heb i
    rw [h] at he
    simpa [S] using congrArg Finset.card he.empty_of_zero
  by_cases ha : n 0 = 0
  · simp [empty 0 ha]
  by_cases hc : n 1 = 0
  · simp [empty 1 hc]
  have h₀ := Nat.pos_of_ne_zero ha
  have h₁ := Nat.pos_of_ne_zero hc
  have hfactor : 0 < scaleFactor := by decide
  obtain ⟨W⟩ := sweep_exists T (a := scaleFactor*n 1) (b := scaleFactor*n 0) (c := n 2)
    (Nat.mul_pos hfactor h₁) (Nat.mul_pos hfactor h₀) (scaleNode (n 0*n 1) 0) S
    (by rw [initial_caps n h₀ h₁]; exact heb)
  simpa only [S,card_univ] using comparison_from_sweep h₀ h₁ W

/-- The two inequalities of the rectangular comparison with factor 364. -/
theorem rectangular_constant_comparison_364 (n : Fin 3 → ℕ) :
    boxMaximum n ≤ rectangularTournamentMaximum n ∧
      rectangularTournamentMaximum n ≤ 364 * boxMaximum n := by
  obtain ⟨U, hu⟩ := rectangularTournamentMaximum_attained n
  exact ⟨(rectangular_constant_comparison n).1,
    by simpa only [Fintype.card_fin] using constant_rectangular_cap_364 U n hu⟩

/-- The cubic comparison for the original extremal functions. -/
theorem finite_size_constant_comparison_364 (n : ℕ) :
    gridMaximum n ≤ tournamentMaximum n ∧ tournamentMaximum n ≤ 364 * gridMaximum n := by
  obtain ⟨T, hT⟩ := tournamentMaximum_attained n
  exact ⟨gridMaximum_le_tournamentMaximum n,
    by simpa only [Fintype.card_fin, gridMaximum] using
      constant_rectangular_cap_364 T (fun _ => n) (T.maxPathLength_le_iff.mp hT)⟩

/-- The bound stated in terms of the three actual longest path lengths. -/
theorem rectangular_path_endpoint_364 {V : Type*} [Fintype V] (T : ColoredTournament V) :
    (Fintype.card V : ℝ) ≤ 364 * (volume T.pathLength : ℝ) ^ (gridExponent / 3) := by
  have h : (Fintype.card V : ℝ) ≤ 364 * (boxMaximum T.pathLength : ℝ) := by
    exact_mod_cast constant_rectangular_cap_364 T T.pathLength (fun i => longest_bound (T.avoid i))
  exact h.trans (mul_le_mul_of_nonneg_left (boxMaximum_le_optimal_power T.pathLength) (by norm_num))

/-- A uniform lower bound at the optimal exponent for color-avoiding paths. -/
theorem path_lower_bound_364 (m : ℕ) :
    ((m : ℝ)/364) ^ (1 / gridExponent) ≤ (guaranteedPath m : ℝ) := by
  let n := guaranteedPath m
  have hnm : m ≤ tournamentMaximum n :=
    guaranteedPath_le_iff_le_tournamentMaximum.mp (le_refl n)
  have hmn : (m : ℝ) ≤ 364 * (gridMaximum n : ℝ) := by
    exact_mod_cast hnm.trans (finite_size_constant_comparison_364 n).2
  have h : (m : ℝ)/364 ≤ (n : ℝ) ^ gridExponent :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 364)).mpr (by
      rw [mul_comm]
      exact hmn.trans (mul_le_mul_of_nonneg_left (gridMaximum_le_rpow n) (by norm_num)))
  have hpos : 0 < gridExponent := lt_of_lt_of_le (by norm_num) one_le_gridExponent
  calc
    _ ≤ ((n : ℝ) ^ gridExponent) ^ (1 / gridExponent) :=
      Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpos.ne', Real.rpow_one]

end Green88.ColoredTournament
