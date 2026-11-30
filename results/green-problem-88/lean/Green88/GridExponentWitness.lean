module

public import Green88.GridExponent

@[expose] public section

namespace Green88

/-- Gowers and Long's 28-point construction, in zero-based coordinates. -/
private def grid9 : Fin 28 → Fin 3 → ℕ :=
  ![![0, 0, 0], ![0, 1, 2], ![1, 2, 0], ![1, 3, 2],
    ![2, 0, 1], ![2, 1, 3], ![3, 2, 1], ![3, 3, 3],
    ![0, 5, 4], ![1, 6, 4], ![2, 7, 4], ![3, 8, 4],
    ![4, 0, 5], ![4, 1, 6], ![4, 2, 7], ![4, 3, 8],
    ![5, 4, 0], ![6, 4, 1], ![7, 4, 2], ![8, 4, 3],
    ![5, 5, 5], ![5, 6, 7], ![6, 7, 5], ![6, 8, 7],
    ![7, 5, 6], ![7, 6, 8], ![8, 7, 6], ![8, 8, 8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem grid9_compare : ∀ i j : Fin 28, i ≠ j → Comparable (grid9 i) (grid9 j) := by
  unfold Comparable TwoLess
  decide

private theorem grid9_bound : ∀ i : Fin 28, ∀ j : Fin 3, grid9 i j < 9 := by decide

theorem gridMaximum_nine : 28 ≤ gridMaximum 9 := by
  classical
  have hinj : Function.Injective grid9 := by
    intro i j heq
    by_contra hn
    have h := grid9_compare i j hn
    rw [heq] at h
    rcases h with ⟨a, _, _, ha, _⟩ | ⟨a, _, _, ha, _⟩ <;> exact lt_irrefl _ ha
  let s := Finset.univ.image grid9
  refine le_boxMaximum ⟨s, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact grid9_compare _ _ (fun he => hne (congrArg grid9 he))
  · intro x hx i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact grid9_bound j i
  · simp [s, Finset.card_image_of_injective _ hinj]

set_option exponentiation.threshold 400 in
theorem gridExponent_gt_303_div_200 : (303 / 200 : ℝ) < gridExponent := by
  have hpow : (9 : ℕ) ^ 303 < 28 ^ 200 := by decide
  have hpow' : (9 : ℝ) ^ (303 : ℕ) < 28 ^ (200 : ℕ) := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity : 0 < (9 : ℝ) ^ (303 : ℕ)) hpow'
  rw [Real.log_pow, Real.log_pow] at hlog
  have hm : (28 : ℝ) ≤ gridMaximum 9 := by exact_mod_cast gridMaximum_nine
  have hθ := Real.log_le_log (by norm_num : (0 : ℝ) < 28)
    (hm.trans (gridMaximum_le_rpow 9))
  norm_num only [Nat.cast_ofNat] at hθ
  rw [Real.log_rpow (by positivity)] at hθ
  apply (mul_lt_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 9))).mp
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem boxMaximum_le_optimal_power (r : Fin 3 → ℕ) :
    (boxMaximum r : ℝ) ≤ (volume r : ℝ) ^ (gridExponent / 3) := by
  have h : (boxMaximum r : ℝ) ^ (3 : ℕ) ≤ gridMaximum (volume r) := by
    exact_mod_cast boxMaximum_cube_le r
  have hn : 0 ≤ (boxMaximum r : ℝ) := by positivity
  have hv : 0 ≤ (volume r : ℝ) := by positivity
  calc
    _ = ((boxMaximum r : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast_mul hn]
      norm_num
    _ ≤ ((volume r : ℝ) ^ gridExponent) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (h.trans (gridMaximum_le_rpow (volume r))) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hv]; congr 1; ring

end Green88
