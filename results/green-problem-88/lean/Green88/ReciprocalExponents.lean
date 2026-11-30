module

public import Green88.FiniteComparison
public import Green88.GridExponent

@[expose] public section

namespace Green88
namespace ColoredTournament

open Filter
open scoped Topology

private theorem order_le_tournamentMaximum (n : ℕ) : n ≤ tournamentMaximum n :=
  (le_gridMaximum n).trans (gridMaximum_le_tournamentMaximum n)

/-- A factor of `C * log(2n)` in the finite comparison preserves the exponent. -/
theorem tournament_logRatio_tendsto :
    Tendsto (logRatio tournamentMaximum) atTop (𝓝 gridExponent) := by
  obtain ⟨C, hC, hcmp⟩ := finite_size_comparison
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.mp grid_logRatio_tendsto).1 a ha,
      eventually_ge_atTop (2 : ℕ)] with n hlow hn
    have hG : (0 : ℝ) < gridMaximum n := by
      exact_mod_cast (show 0 < gridMaximum n from (by omega : 0 < n).trans_le (le_gridMaximum n))
    have hle : (gridMaximum n : ℝ) ≤ tournamentMaximum n := by
      exact_mod_cast gridMaximum_le_tournamentMaximum n
    exact hlow.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hG hle) (log_nat_pos hn).le)
  · intro b hb
    let d := (b - gridExponent) / 2
    have hd : 0 < d := half_pos (sub_pos.mpr hb)
    let K := Real.log C - Real.log d + d * Real.log 2 - 1
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      log_nat_tendsto.eventually_gt_atTop (K / d)] with n hn hbig
    have h1 : 1 ≤ n := by omega
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hH : (0 : ℝ) < tournamentMaximum n := by
      exact_mod_cast (show 0 < tournamentMaximum n from (by omega : 0 < n).trans_le
        (order_le_tournamentMaximum n))
    have hL : 0 < Real.log (2 * (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.log_pos (by linarith)
    have hHbound : (tournamentMaximum n : ℝ) ≤
        (C * Real.log (2 * (n : ℝ))) * (n : ℝ) ^ gridExponent :=
      (hcmp n h1).2.trans (mul_le_mul_of_nonneg_left (gridMaximum_le_rpow n) (mul_pos hC hL).le)
    have hlogH := Real.log_le_log hH hHbound
    rw [Real.log_mul (mul_pos hC hL).ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_rpow hp, Real.log_mul hC.ne' hL.ne'] at hlogH
    have haux := Real.log_le_sub_one_of_pos (mul_pos hd hL)
    have hlog2n := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'
    rw [hlog2n] at hlogH
    rw [Real.log_mul hd.ne' hL.ne', hlog2n] at haux
    have hgap := (div_lt_iff₀ hd).mp hbig
    apply (div_lt_iff₀ (log_nat_pos hn)).mpr
    change Real.log (tournamentMaximum n : ℝ) < b * Real.log (n : ℝ)
    dsimp [K] at hgap
    have he : b = gridExponent + 2 * d := by dsimp [d]; ring
    rw [he]
    nlinarith only [hlogH, haux, hgap]

private theorem guaranteedPath_tendsto : Tendsto guaranteedPath atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_gt_atTop (tournamentMaximum n)] with m hm
  exact (lt_of_not_ge (fun h => (not_le_of_gt hm)
    (guaranteedPath_le_iff_le_tournamentMaximum.mp h))).le

private theorem log_pred_div :
    Tendsto (fun k : ℕ => Real.log ((k - 1 : ℕ) : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun k : ℕ => Real.log 2 / Real.log (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_tendsto
  have hl : Tendsto (fun k : ℕ => 1 - Real.log 2 / Real.log (k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hp2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hq : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (k : ℝ) / 2) hq
    rw [Real.log_div hp.ne' (by norm_num)] at hlog
    have hh := div_le_div_of_nonneg_right hlog (log_nat_pos hk).le
    rwa [sub_div, div_self (log_nat_pos hk).ne'] at hh
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hp : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hle : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    exact (div_le_iff₀ (log_nat_pos hk)).mpr (by simpa using Real.log_le_log hp hle)

/-- The logarithmic growth exponent of the guaranteed longest color-avoiding
path is the reciprocal of the optimal grid exponent. -/
theorem path_logRatio_tendsto :
    Tendsto (logRatio guaranteedPath) atTop (𝓝 (1 / gridExponent)) := by
  let k := guaranteedPath
  have hpred : Tendsto (fun m : ℕ => k m - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [guaranteedPath_tendsto.eventually_ge_atTop (n + 1)] with m hm
    change n ≤ guaranteedPath m - 1
    omega
  have hlow : Tendsto (fun m => logRatio tournamentMaximum (k m - 1) *
      (Real.log ((k m - 1 : ℕ) : ℝ) / Real.log (k m : ℝ))) atTop (𝓝 gridExponent) := by
    simpa only [mul_one, Function.comp_def] using
      (tournament_logRatio_tendsto.comp hpred).mul (log_pred_div.comp guaranteedPath_tendsto)
  have hhigh : Tendsto (fun m => logRatio tournamentMaximum (k m)) atTop (𝓝 gridExponent) :=
    tournament_logRatio_tendsto.comp guaranteedPath_tendsto
  have hratio : Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log (k m : ℝ))
      atTop (𝓝 gridExponent) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [guaranteedPath_tendsto.eventually_ge_atTop 3] with m hm
      change 3 ≤ k m at hm
      have hp : 0 < Real.log (k m : ℝ) := log_nat_pos (by omega)
      have hpre : 0 < Real.log ((k m - 1 : ℕ) : ℝ) := log_nat_pos (by omega)
      have hn : ¬ k m ≤ k m - 1 := by omega
      have hleft : tournamentMaximum (k m - 1) < m :=
        lt_of_not_ge (fun h => hn (guaranteedPath_le_iff_le_tournamentMaximum.mpr h))
      have hleftPos : (0 : ℝ) < tournamentMaximum (k m - 1) := by
        exact_mod_cast (show 0 < tournamentMaximum (k m - 1) from
          (by omega : 0 < k m - 1).trans_le (order_le_tournamentMaximum _))
      have hcast : (tournamentMaximum (k m - 1) : ℝ) ≤ m := by exact_mod_cast hleft.le
      have hl := div_le_div_of_nonneg_right (Real.log_le_log hleftPos hcast) hp.le
      calc
        _ = Real.log (tournamentMaximum (k m - 1) : ℝ) / Real.log (k m : ℝ) := by
          unfold logRatio
          rw [div_mul_div_comm, mul_comm (Real.log (tournamentMaximum (k m - 1) : ℝ)),
            mul_div_mul_left _ _ hpre.ne']
        _ ≤ _ := hl
    · filter_upwards [eventually_ge_atTop (1 : ℕ),
        guaranteedPath_tendsto.eventually_ge_atTop 2] with m hm hk
      have h : m ≤ tournamentMaximum (k m) := guaranteedPath_le_iff_le_tournamentMaximum.mp le_rfl
      have hp : (0 : ℝ) < m := by exact_mod_cast hm
      have hcast : (m : ℝ) ≤ tournamentMaximum (k m) := by exact_mod_cast h
      exact div_le_div_of_nonneg_right (Real.log_le_log hp hcast) (log_nat_pos hk).le
  have hr : 0 < gridExponent := (by norm_num : (0 : ℝ) < 1).trans_le one_le_gridExponent
  convert (tendsto_const_nhds (x := (1 : ℝ))).div hratio hr.ne' using 1
  funext m
  exact (one_div_div (Real.log (m : ℝ)) (Real.log (k m : ℝ))).symm

/-- Both limiting exponents from the manuscript, in terms of the specified
supremum over grid sizes. -/
theorem reciprocal_exponents :
    Tendsto (logRatio gridMaximum) atTop (𝓝 gridExponent) ∧
    Tendsto (logRatio guaranteedPath) atTop (𝓝 (1 / gridExponent)) :=
  ⟨grid_logRatio_tendsto, path_logRatio_tendsto⟩


/-- Exponents that give a uniform power lower bound with a positive coefficient. -/
def PathPowerBound (b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ b ≤ guaranteedPath m

private theorem one_le_guaranteedPath {m : ℕ} (hm : 1 ≤ m) : 1 ≤ guaranteedPath m := by
  obtain ⟨T, hT⟩ := guaranteedPath_attained m
  exact (T.maxPathLength_pos hm).trans_le hT

private theorem uniform_below_optimal {b : ℝ} (hb : b < 1 / gridExponent) : PathPowerBound b := by
  have ev := (tendsto_order.mp path_logRatio_tendsto).1 b hb
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ev
  let M := max M₀ 2
  have hM : (1 : ℝ) ≤ M := by
    exact_mod_cast (show 1 ≤ M from (by decide : 1 ≤ 2).trans (le_max_right _ _))
  let B := (M : ℝ) ^ max b 0
  have hB : 1 ≤ B := Real.one_le_rpow hM (le_max_right _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hc : 1 / B ≤ 1 := (div_le_iff₀ hBp).mpr (by simpa using hB)
  refine ⟨1 / B, by positivity, ?_⟩
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hlarge : M ≤ m
  · have hlog := (lt_div_iff₀ (log_nat_pos ((le_max_right _ _).trans hlarge))).mp
      (hM₀ m ((le_max_left _ _).trans hlarge))
    have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm'
    rw [← Real.log_rpow hm0 b] at hlog
    have hpow : (m : ℝ) ^ b ≤ guaranteedPath m := by
      apply le_of_not_gt
      intro h
      have hpos : (0 : ℝ) < guaranteedPath m := by
        exact_mod_cast (show 0 < guaranteedPath m from one_le_guaranteedPath hm)
      exact (not_lt_of_ge (Real.log_lt_log hpos h).le) hlog
    exact (by simpa using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) b) :
      1 / B * (m : ℝ) ^ b ≤ (m : ℝ) ^ b).trans hpow
  · have hcast : (m : ℝ) ≤ M := by exact_mod_cast (lt_of_not_ge hlarge).le
    have hp : (m : ℝ) ^ b ≤ B :=
      (Real.rpow_le_rpow_of_exponent_le hm' (le_max_left b 0)).trans
        (Real.rpow_le_rpow (by positivity) hcast (le_max_right _ _))
    have h : (1 / B) * (m : ℝ) ^ b ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hBp).mpr (by simpa using hp)
    exact h.trans (by exact_mod_cast one_le_guaranteedPath hm)

private theorem uniform_at_most_optimal {b : ℝ} (hb : PathPowerBound b) :
    b ≤ 1 / gridExponent := by
  obtain ⟨c, hc, hpow⟩ := hb
  have hdiv : Tendsto (fun m : ℕ => Real.log c / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_tendsto
  have hlim : Tendsto (fun m : ℕ => Real.log c / Real.log (m : ℝ) + b) atTop (𝓝 b) := by
    simpa using hdiv.add (tendsto_const_nhds (x := b))
  apply le_of_tendsto_of_tendsto hlim path_logRatio_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hm0 b)) (hpow m (by omega))
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hm0 b).ne', Real.log_rpow hm0 b] at hlog
  apply (le_div_iff₀ (log_nat_pos hm)).mpr
  rw [add_mul, div_mul_cancel₀ _ (log_nat_pos hm).ne']
  exact hlog

/-- In the uniform lower-bound sense the optimal exponent is also the
reciprocal grid exponent, whether or not a coefficient exists at the endpoint. -/
theorem optimal_power_exponent : sSup {b : ℝ | PathPowerBound b} = 1 / gridExponent := by
  have hs : ({b : ℝ | PathPowerBound b} : Set ℝ).Nonempty :=
    ⟨1 / gridExponent - 1, uniform_below_optimal (by linarith)⟩
  have hbd : BddAbove {b : ℝ | PathPowerBound b} :=
    ⟨1 / gridExponent, fun _ h => uniform_at_most_optimal h⟩
  refine le_antisymm (csSup_le hs (fun _ h => uniform_at_most_optimal h)) ?_
  apply le_of_not_gt
  intro h
  obtain ⟨b, h₁, h₂⟩ := exists_between h
  exact (not_lt_of_ge (le_csSup hbd (uniform_below_optimal h₂))) h₁

end ColoredTournament
end Green88
