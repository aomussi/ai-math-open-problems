module

public import Green88.ConstantComparison
public import Green88.IntervalPartition

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath

/-- Every tournament with the three separate caps has at most four times the
maximum size of a 2-comparable set in the corresponding rectangular grid. -/
theorem constant_rectangular_cap_four {V : Type*} [Fintype V]
    (T : ColoredTournament V) (n : Fin 3 → ℕ)
    (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    Fintype.card V ≤ 4 * boxMaximum n := by
  classical
  obtain ⟨w, _, hcard, ⟨I⟩⟩ :=
    retain_unscaled_intervals (univ : Finset V) (hb 0)
  have hbox := I.comparable_rectangle T
    (T.induced_path_bound w 1 (hb 1)) (T.induced_path_bound w 2 (hb 2))
  have hn : (![n 0, n 1, n 2] : Fin 3 → ℕ) = n := by
    funext i
    fin_cases i <;> rfl
  rw [hn] at hbox
  have hw : w.card ≤ boxMaximum n := le_boxMaximum hbox
  exact (by simpa only [card_univ] using hcard : Fintype.card V ≤ 4 * w.card).trans
    (Nat.mul_le_mul_left 4 hw)

/-- The two inequalities for rectangular extremal functions, including zero caps. -/
theorem rectangular_constant_comparison_four (n : Fin 3 → ℕ) :
    boxMaximum n ≤ rectangularTournamentMaximum n ∧
      rectangularTournamentMaximum n ≤ 4 * boxMaximum n := by
  obtain ⟨T, _, hb⟩ := (grid_equivalence (boxMaximum n) n).mpr (boxMaximum_attained n)
  obtain ⟨U, hu⟩ := rectangularTournamentMaximum_attained n
  exact ⟨le_rectangularTournamentMaximum T hb,
    by simpa only [Fintype.card_fin] using constant_rectangular_cap_four U n hu⟩

/-- The finite-size comparison for \(G(n)\) and \(H(n)\). -/
theorem finite_size_constant_comparison_four (n : ℕ) :
    gridMaximum n ≤ tournamentMaximum n ∧ tournamentMaximum n ≤ 4 * gridMaximum n := by
  obtain ⟨T, hT⟩ := tournamentMaximum_attained n
  exact ⟨gridMaximum_le_tournamentMaximum n,
    by simpa only [Fintype.card_fin, gridMaximum] using
      constant_rectangular_cap_four T (fun _ => n) (T.maxPathLength_le_iff.mp hT)⟩

/-- The rectangular endpoint using the three actual longest path lengths. -/
theorem rectangular_path_endpoint_four {V : Type*} [Fintype V] (T : ColoredTournament V) :
    (Fintype.card V : ℝ) ≤ 4 * (volume T.pathLength : ℝ) ^ (gridExponent / 3) := by
  have h : (Fintype.card V : ℝ) ≤ 4 * (boxMaximum T.pathLength : ℝ) := by
    exact_mod_cast constant_rectangular_cap_four T T.pathLength (fun i => longest_bound (T.avoid i))
  exact h.trans (mul_le_mul_of_nonneg_left (boxMaximum_le_optimal_power T.pathLength) (by norm_num))

/-- The uniform color-avoiding path lower bound at the reciprocal exponent. -/
theorem path_lower_bound_four (m : ℕ) :
    ((m : ℝ) / 4) ^ (1 / gridExponent) ≤ (guaranteedPath m : ℝ) := by
  let n := guaranteedPath m
  have ht : m ≤ tournamentMaximum n :=
    guaranteedPath_le_iff_le_tournamentMaximum.mp (le_refl n)
  have hm : (m : ℝ) ≤ 4 * (gridMaximum n : ℝ) := by
    exact_mod_cast ht.trans (finite_size_constant_comparison_four n).2
  have h : (m : ℝ) / 4 ≤ (n : ℝ) ^ gridExponent :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by
      rw [mul_comm]
      exact hm.trans (mul_le_mul_of_nonneg_left (gridMaximum_le_rpow n) (by norm_num)))
  have hpos : 0 < gridExponent := lt_of_lt_of_le (by norm_num) one_le_gridExponent
  calc
    _ ≤ ((n : ℝ) ^ gridExponent) ^ (1 / gridExponent) :=
      Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpos.ne', Real.rpow_one]

end Green88.ColoredTournament
