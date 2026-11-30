module

public import Green88.ExtremalFunctions
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Green88

open Filter
open scoped Topology

/-- The log-log growth ratio of a positive integer-valued function. -/
noncomputable def logRatio (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (f n : ℝ) / Real.log (n : ℝ)

private def gridRatios : Set ℝ := (logRatio gridMaximum) '' Set.Ici 2

/-- The optimal grid exponent, defined by the supremum over all sides at least two. -/
noncomputable def gridExponent : ℝ := sSup ((logRatio gridMaximum) '' Set.Ici 2)

theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

private theorem grid_pos {n : ℕ} (h : 0 < n) : (0 : ℝ) < gridMaximum n := by
  exact_mod_cast h.trans_le (le_gridMaximum n)

private theorem logRatio_grid_lower {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logRatio gridMaximum n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := Real.log_le_log hp (show (n : ℝ) ≤ gridMaximum n by exact_mod_cast le_gridMaximum n)
  exact (le_div_iff₀ (log_nat_pos hn)).mpr (by simpa using h)

private theorem gridRatios_nonempty : gridRatios.Nonempty :=
  ⟨logRatio gridMaximum 2, ⟨2, by simp, rfl⟩⟩

private theorem gridRatios_bound :
    ∃ a : ℝ, a < 2 ∧ ∀ b ∈ gridRatios, b ≤ a := by
  obtain ⟨θ, _, hθ, hrect⟩ := rectangular_exponent
  refine ⟨3 * θ, by linarith, ?_⟩
  rintro b ⟨n, hn, rfl⟩
  have hn' : 2 ≤ n := hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨S, hc, hr, hs⟩ := boxMaximum_attained (fun _ => n)
  have h := hrect _ S hc hr
  rw [hs, volume, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow] at h
  have hpw : (gridMaximum n : ℝ) ≤ (n : ℝ) ^ (3 * θ) := calc
    _ ≤ ((n : ℝ) ^ (3 : ℕ)) ^ θ := h
    _ = _ := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hp.le 3 θ).symm
  have hlog := Real.log_le_log (grid_pos (by omega)) hpw
  rw [Real.log_rpow hp] at hlog
  exact (div_le_iff₀ (log_nat_pos hn')).mpr hlog

private theorem logRatio_le_gridExponent {n : ℕ} (hn : 2 ≤ n) :
    logRatio gridMaximum n ≤ gridExponent := by
  obtain ⟨a, _, ha⟩ := gridRatios_bound
  exact le_csSup ⟨a, ha⟩ ⟨n, hn, rfl⟩

theorem one_le_gridExponent : 1 ≤ gridExponent :=
  (logRatio_grid_lower (n := 2) le_rfl).trans (logRatio_le_gridExponent (n := 2) le_rfl)

theorem gridExponent_lt_two : gridExponent < 2 := by
  obtain ⟨a, ha, hb⟩ := gridRatios_bound
  exact (csSup_le gridRatios_nonempty hb).trans_lt ha

theorem gridMaximum_le_rpow (n : ℕ) : (gridMaximum n : ℝ) ≤ (n : ℝ) ^ gridExponent := by
  by_cases hn : 2 ≤ n
  · have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := (div_le_iff₀ (log_nat_pos hn)).mp (logRatio_le_gridExponent hn)
    rw [← Real.log_rpow hp] at h
    exact le_of_not_gt (fun hlt =>
      (not_lt_of_ge h) (Real.log_lt_log (Real.rpow_pos_of_pos hp _) hlt))
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl
    · simp
      positivity
    · simp

theorem log_nat_tendsto : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The supremum defining the grid exponent is also the asymptotic exponent. -/
theorem grid_logRatio_tendsto : Tendsto (logRatio gridMaximum) atTop (𝓝 gridExponent) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, ⟨q, hq, rfl⟩, hqa⟩ := exists_lt_of_lt_csSup gridRatios_nonempty ha
    have hq2 : 2 ≤ q := hq
    let b := logRatio gridMaximum q
    have hqlog := log_nat_pos hq2
    have hb : 0 < b := (by norm_num : (0 : ℝ) < 1).trans_le (logRatio_grid_lower hq2)
    have hba : 0 < b - a := sub_pos.mpr hqa
    have hmul : b * Real.log (q : ℝ) = Real.log (gridMaximum q : ℝ) :=
      div_mul_cancel₀ _ hqlog.ne'
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      log_nat_tendsto.eventually_gt_atTop (Real.log (gridMaximum q : ℝ) / (b - a))] with n hn hlarge
    have hprod := (div_lt_iff₀ hba).mp hlarge
    let k := Nat.log q n
    have hqpow : q ^ k ≤ n := Nat.pow_log_le_self q (by omega)
    have hnpow : n < q ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have lower : gridMaximum q ^ k ≤ gridMaximum n :=
      (gridMaximum_pow q k).trans (gridMaximum_mono hqpow)
    have hpG := grid_pos (n := q) (by omega)
    have logLower := Real.log_le_log (pow_pos hpG k) (show
      (gridMaximum q : ℝ) ^ k ≤ (gridMaximum n : ℝ) by exact_mod_cast lower)
    rw [Real.log_pow] at logLower
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have logUpper := Real.log_lt_log hp (show (n : ℝ) < (q : ℝ) ^ (k + 1) by exact_mod_cast hnpow)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at logUpper
    have hlogMul := mul_lt_mul_of_pos_left logUpper hb
    have hlogMul' : b * Real.log (n : ℝ) < ((k : ℝ) + 1) * Real.log (gridMaximum q : ℝ) := by
      calc
        _ < b * (((k : ℝ) + 1) * Real.log (q : ℝ)) := hlogMul
        _ = _ := by rw [← hmul]; ring
    apply (lt_div_iff₀ (log_nat_pos hn)).mpr
    nlinarith only [hprod, logLower, hlogMul']
  · intro a ha
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (logRatio_le_gridExponent hn).trans_lt ha

end Green88
