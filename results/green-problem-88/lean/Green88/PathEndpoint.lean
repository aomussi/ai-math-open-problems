module

public import Green88.FiniteComparison
public import Green88.GridExponent

@[expose] public section

namespace Green88
namespace ColoredTournament

open DirectedPath

/-- The endpoint estimate with the exact first-axis stretch. It applies to
every feasible order and path cap, including tournaments with cycles in all
three deletion digraphs. -/
theorem path_cap_with_stretch {m n : ℕ} (hm : 0 < m) (h : Feasible n m) :
    (3 * (m : ℝ) / 4) ^ (1 / gridExponent) ≤
      (intervalStretch m : ℝ) ^ (1 / 3 : ℝ) * n := by
  obtain ⟨T, hb⟩ := h
  let A := intervalStretch m
  let r : Fin 3 → ℕ := ![A*n,n,n]
  obtain ⟨S, hS, hr, hc⟩ := T.one_coordinate_embedding hm (fun _ => n)
    ((T.maxPathLength_le_iff).mp hb)
  have hbox : S.card ≤ boxMaximum r := le_boxMaximum ⟨S, hS, hr, rfl⟩
  have hsize : (3 : ℝ) * m ≤ 4 * boxMaximum r := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hbox)
  let x := (3 : ℝ) * (m : ℝ) / 4
  let R := (volume r : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hρ : 0 < gridExponent := (by norm_num : (0 : ℝ) < 1).trans_le one_le_gridExponent
  have hxt : x ≤ boxMaximum r := by dsimp [x]; linarith
  have hcub : (boxMaximum r : ℝ) ^ (3 : ℕ) ≤ gridMaximum (volume r) := by
    exact_mod_cast boxMaximum_cube_le r
  have hcub' : x ^ (3 : ℕ) ≤ R ^ gridExponent :=
    (pow_le_pow_left₀ hx hxt 3).trans (hcub.trans (gridMaximum_le_rpow (volume r)))
  let e := (1 : ℝ) / (3 * gridExponent)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hxe : 3 * e = 1 / gridExponent := by dsimp [e]; field_simp
  have hRe : gridExponent * e = 1 / 3 := by dsimp [e]; field_simp
  have hvol : R = (A : ℝ) * (n : ℝ) ^ (3 : ℕ) := by
    simp [R, r, volume, Fin.prod_univ_three]
    ring
  have hvp : R ^ (1 / 3 : ℝ) = (A : ℝ) ^ (1 / 3 : ℝ) * n := by
    rw [hvol, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ n) 3 (1 / 3)]
    norm_num
  calc
    _ = (x ^ (3 : ℕ)) ^ e := by
      rw [← Real.rpow_natCast_mul hx 3 e, Nat.cast_ofNat, hxe]
    _ ≤ (R ^ gridExponent) ^ e := Real.rpow_le_rpow (by positivity) hcub' he
    _ = _ := by rw [← Real.rpow_mul hR, hRe, hvp]

/-- The optimal-exponent lower bound, with a cube root of the logarithm in
the denominator, holds at every positive tournament order. -/
theorem path_lower_bound_with_log :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ (1 / gridExponent) / Real.log (2 * (m : ℝ)) ^ (1 / 3 : ℝ)
        ≤ guaranteedPath m := by
  let k := ((3 : ℝ) / 4) ^ (1 / gridExponent)
  let a := (514 : ℝ) ^ (1 / 3 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨k / a, div_pos hk ha, ?_⟩
  intro m hm
  let L := Real.log (2 * (m : ℝ))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLp : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL _
  have hc := path_cap_with_stretch hm (guaranteedPath_attained m)
  have hpower : (3 * (m : ℝ) / 4) ^ (1 / gridExponent) =
      k * (m : ℝ) ^ (1 / gridExponent) := by
    rw [show 3 * (m : ℝ) / 4 = (3 / 4) * (m : ℝ) by ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  rw [hpower] at hc
  have hcap : (intervalStretch m : ℝ) ^ (1 / 3 : ℝ) ≤ a * L ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (514 * L) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (intervalStretch_le hm) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hL.le
  have hmul := hc.trans (mul_le_mul_of_nonneg_right hcap (show (0 : ℝ) ≤ guaranteedPath m by positivity))
  change k / a * (m : ℝ) ^ (1 / gridExponent) / L ^ (1 / 3 : ℝ) ≤ _
  rw [div_mul_eq_mul_div, div_div]
  exact (div_le_iff₀ (mul_pos ha hLp)).mpr (by simpa only [mul_comm (a * L ^ (1 / 3 : ℝ))] using hmul)

end ColoredTournament
end Green88
