module

public import Green88.PathPruning
public import Green88.BoxConcatenation
public import Green88.GridExponentWitness

@[expose] public section

namespace Green88.ColoredTournament

open DirectedPath Finset
open scoped BigOperators

private def shorter (n : ℕ) : ℕ := (94*n-1)/95

private theorem shorter_pred (n : ℕ) : shorter n ≤ n-1 := by
  unfold shorter
  omega

private theorem cutoff_deficit (n : ℕ) : 94 * (n-(shorter n+1)) ≤ shorter n+1 := by
  unfold shorter
  omega

private theorem shorter_rat (n : ℕ) : (shorter n : ℚ) ≤ (94/95 : ℚ) * n := by
  have h : 95 * shorter n ≤ 94*n := by
    unfold shorter
    omega
  have hq : (95 : ℚ) * shorter n ≤ 94 * n := by exact_mod_cast h
  linarith only [hq]

private def contract (n : Fin 3 → ℕ) : Fin 3 → ℕ := ![shorter (n 0), shorter (n 1), n 2]

private def capsAfter (n : Fin 3 → ℕ) : ℕ → Fin 3 → ℕ
  | 0 => n
  | t+1 => contract (capsAfter n t)

private theorem capsAfter_zero_first (n : Fin 3 → ℕ) (t : ℕ) :
    capsAfter n t 0 ≤ n 0 - t := by
  induction t with
  | zero => simp [capsAfter]
  | succ t ih =>
    have h := shorter_pred (capsAfter n t 0)
    change shorter (capsAfter n t 0) ≤ n 0 - (t+1)
    omega

private theorem capsAfter_last (n : Fin 3 → ℕ) (t : ℕ) : capsAfter n t 2 = n 2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem capsAfter_ratio (n : Fin 3 → ℕ) (i : Fin 3) (hi : i ≠ 2) (t : ℕ) :
    (capsAfter n t i : ℚ) ≤ (94/95 : ℚ)^t * n i := by
  induction t with
  | zero => simp [capsAfter]
  | succ t ih =>
    have hc : (capsAfter n (t+1)) i = shorter (capsAfter n t i) := by
      fin_cases i
      · rfl
      · rfl
      · exact (hi rfl).elim
    rw [hc]
    calc
      _ ≤ (94/95 : ℚ) * capsAfter n t i := shorter_rat _
      _ ≤ (94/95 : ℚ) * ((94/95 : ℚ)^t * n i) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private theorem prune_stage {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    (n : Fin 3 → ℕ) (s : Finset V)
    (hb : ∀ i, PathBoundOn (T.avoid i) s (n i)) :
    ∃ t ⊆ s, (∀ i, PathBoundOn (T.avoid i) t (contract n i)) ∧
      s.card ≤ t.card + 120 * boxMaximum n := by
  obtain ⟨u, hus, h₀, hu⟩ := T.prune_near_cap s n 0
    (length := shorter (n 0)+1) (by omega) (cutoff_deficit (n 0)) hb
  obtain ⟨v, hvu, h₁, hv⟩ := T.prune_near_cap u n 1
    (length := shorter (n 1)+1) (by omega) (cutoff_deficit (n 1)) (fun j => (hb j).mono hus)
  refine ⟨v, hvu.trans hus, ?_, by omega⟩
  intro j
  fin_cases j
  · simpa [contract] using h₀.mono hvu
  · simpa [contract] using h₁
  · exact (hb 2).mono (hvu.trans hus)

private theorem repeated_pruning {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    (n : Fin 3 → ℕ) (s : Finset V) (hb : ∀ i, PathBoundOn (T.avoid i) s (n i)) (t : ℕ) :
    ∃ u ⊆ s, (∀ i, PathBoundOn (T.avoid i) u (capsAfter n t i)) ∧
      s.card ≤ u.card + 120 * ∑ j ∈ range t, boxMaximum (capsAfter n j) := by
  induction t with
  | zero => exact ⟨s, Subset.rfl, hb, by simp⟩
  | succ t ih =>
    obtain ⟨u, hus, huv, hu⟩ := ih
    obtain ⟨v, hvu, hvn, hv⟩ := prune_stage T (capsAfter n t) u huv
    refine ⟨v, hvu.trans hus, hvn, ?_⟩
    rw [sum_range_succ, Nat.mul_add]
    omega

/-- The order of a three-colored tournament is at most 11,400 times the
2-comparable grid maximum with its three separate path caps. -/
theorem constant_rectangular_cap {V : Type*} [Fintype V]
    (T : ColoredTournament V) (n : Fin 3 → ℕ)
    (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    Fintype.card V ≤ 11400 * boxMaximum n := by
  classical
  have hb' : ∀ i, PathBoundOn (T.avoid i) (univ : Finset V) (n i) :=
    fun i p h _ => hb i p h
  obtain ⟨u, _, hU, hcard⟩ := repeated_pruning T n univ hb' (n 0)
  have hz : capsAfter n (n 0) 0 = 0 := by simpa using capsAfter_zero_first n (n 0)
  have hZero := hU 0
  rw [hz] at hZero
  have hempty := hZero.empty_of_zero
  rw [hempty, card_empty, zero_add, card_univ] at hcard
  have hboxes := boxMaximum_contract_sum (n 0) n (capsAfter n)
    (capsAfter_ratio n 0 (by decide)) (capsAfter_ratio n 1 (by decide)) (capsAfter_last n)
  simpa only [← Nat.mul_assoc] using hcard.trans (Nat.mul_le_mul_left 120 hboxes)

/-- H(n₁,n₂,n₃), with the caps represented by a function on the three colors. -/
noncomputable def rectangularTournamentMaximum (n : Fin 3 → ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun m => ∃ T : ColoredTournament (Fin m), ∀ i, PathBound (T.avoid i) (n i))
    ((max (n 0) (max (n 1) (n 2)))^2)

theorem rectangularTournamentMaximum_attained (n : Fin 3 → ℕ) :
    ∃ T : ColoredTournament (Fin (rectangularTournamentMaximum n)),
      ∀ i, PathBound (T.avoid i) (n i) := by
  classical
  obtain ⟨T, _⟩ := feasible_zero 0
  have h : ∃ T : ColoredTournament (Fin 0), ∀ i, PathBound (T.avoid i) (n i) := by
    refine ⟨T, fun i p hp => hp.1.length_le_card.trans ?_⟩
    simp
  unfold rectangularTournamentMaximum
  exact Nat.findGreatest_spec (P := fun m => ∃ T : ColoredTournament (Fin m),
    ∀ i, PathBound (T.avoid i) (n i)) (Nat.zero_le _) h

theorem le_rectangularTournamentMaximum {n : Fin 3 → ℕ} {m : ℕ}
    (T : ColoredTournament (Fin m)) (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    m ≤ rectangularTournamentMaximum n := by
  classical
  let cap := max (n 0) (max (n 1) (n 2))
  have hn (i : Fin 3) : n i ≤ cap := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hfeasible : Feasible cap m := ⟨T,
    T.maxPathLength_le_iff.mpr (fun i p hp => (hb i p hp).trans (hn i))⟩
  exact Nat.le_findGreatest hfeasible.le_square ⟨T,hb⟩

/-- The constant-factor comparison for the rectangular extremal functions. -/
theorem rectangular_constant_comparison (n : Fin 3 → ℕ) :
    boxMaximum n ≤ rectangularTournamentMaximum n ∧
      rectangularTournamentMaximum n ≤ 11400 * boxMaximum n := by
  obtain ⟨T, _, hb⟩ := (grid_equivalence (boxMaximum n) n).mpr (boxMaximum_attained n)
  obtain ⟨U, hu⟩ := rectangularTournamentMaximum_attained n
  exact ⟨le_rectangularTournamentMaximum T hb,
    by simpa only [Fintype.card_fin] using constant_rectangular_cap U n hu⟩

/-- The two-sided comparison with the original G(n) and H(n). -/
theorem finite_size_constant_comparison (n : ℕ) :
    gridMaximum n ≤ tournamentMaximum n ∧ tournamentMaximum n ≤ 11400 * gridMaximum n := by
  obtain ⟨T, hT⟩ := tournamentMaximum_attained n
  exact ⟨gridMaximum_le_tournamentMaximum n,
    by simpa only [Fintype.card_fin, gridMaximum] using
      constant_rectangular_cap T (fun _ => n) (T.maxPathLength_le_iff.mp hT)⟩

/-- The rectangular power bound with the explicit factor of the paper. -/
theorem rectangular_path_cap_11400 {V : Type*} [Fintype V]
    (T : ColoredTournament V) (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    (Fintype.card V : ℝ) ≤ 11400 * (volume n : ℝ) ^ (gridExponent / 3) := by
  have h : (Fintype.card V : ℝ) ≤ 11400 * (boxMaximum n : ℝ) := by
    exact_mod_cast constant_rectangular_cap T n hb
  exact h.trans (mul_le_mul_of_nonneg_left (boxMaximum_le_optimal_power n) (by norm_num))

/-- The power bound stated in terms of the exact three longest path lengths. -/
theorem rectangular_path_endpoint_11400 {V : Type*} [Fintype V] (T : ColoredTournament V) :
    (Fintype.card V : ℝ) ≤ 11400 * (volume T.pathLength : ℝ) ^ (gridExponent / 3) :=
  rectangular_path_cap_11400 T T.pathLength (fun i => longest_bound (T.avoid i))

/-- The optimal-exponent path lower bound with the same explicit factor. -/
theorem path_lower_bound_11400 (m : ℕ) :
    ((m : ℝ)/11400) ^ (1 / gridExponent) ≤ (guaranteedPath m : ℝ) := by
  let n := guaranteedPath m
  have hnm : m ≤ tournamentMaximum n :=
    guaranteedPath_le_iff_le_tournamentMaximum.mp (le_refl n)
  have hmn : (m : ℝ) ≤ 11400 * (gridMaximum n : ℝ) := by
    exact_mod_cast hnm.trans (finite_size_constant_comparison n).2
  have h : (m : ℝ)/11400 ≤ (n : ℝ) ^ gridExponent :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 11400)).mpr (by
      rw [mul_comm]
      exact hmn.trans (mul_le_mul_of_nonneg_left (gridMaximum_le_rpow n) (by norm_num)))
  have hpos : 0 < gridExponent := lt_of_lt_of_le (by norm_num) one_le_gridExponent
  calc
    _ ≤ ((n : ℝ) ^ gridExponent) ^ (1 / gridExponent) :=
      Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpos.ne', Real.rpow_one]

end Green88.ColoredTournament
