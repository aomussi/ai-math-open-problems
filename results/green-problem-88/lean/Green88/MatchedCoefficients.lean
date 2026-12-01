module

public import Green88.DensityIntervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Green88.MatchedComparison

def Admissible (s : ℝ) : Prop := 0 < s ∧ s < 1/2 ∧ 0 ≤ 1-4*s+s^2

noncomputable def separation (s : ℝ) : ℝ := s/(1-s)
noncomputable def gridCoefficient (s : ℝ) : ℝ := 8*(1-s)/(1-2*s)
noncomputable def deficitCoefficient (s : ℝ) : ℝ := 2/s-1

theorem Admissible.smaller {s t : ℝ} (hs : Admissible s) (ht : 0 < t) (hle : t ≤ s) :
    Admissible t := by
  refine ⟨ht, hle.trans_lt hs.2.1, ?_⟩
  have hn : 0 ≤ 4-s-t := by linarith only [hs.2.1, hle]
  nlinarith only [hs.2.2, mul_nonneg (sub_nonneg.mpr hle) hn]

theorem separation_nonneg {s : ℝ} (hs : Admissible s) : 0 ≤ separation s := by
  unfold separation
  exact div_nonneg hs.1.le (by linarith only [hs.2.1])

theorem separation_lt_one {s : ℝ} (hs : Admissible s) : separation s < 1 := by
  unfold separation
  apply (div_lt_iff₀ (by linarith only [hs.2.1])).mpr
  linarith only [hs.2.1]

theorem allowance_nonneg {s : ℝ} (hs : Admissible s) : 0 ≤ s⁻¹ - 1 := by
  rw [sub_nonneg, ← one_div]
  apply (le_div_iff₀ hs.1).mpr
  linarith only [hs.2.1]

theorem forward_allowance_le {s : ℝ} (hs : Admissible s) :
    s⁻¹ ≤ (1-separation s) * (2/s) - 1 := by
  unfold separation
  have h₀ : 0 < 1-s := by linarith only [hs.2.1]
  rw [le_sub_iff_add_le, ← one_div]
  have he : (1/s+1) * (s*(1-s)) = 1-s^2 := by
    field_simp [hs.1.ne']
    ring
  have hf : ((1-s/(1-s))*(2/s)) * (s*(1-s)) = 2-4*s := by
    field_simp [hs.1.ne', h₀.ne']
    ring
  apply le_of_mul_le_mul_right _ (mul_pos hs.1 h₀)
  rw [he, hf]
  linarith only [hs.2.2]

theorem gridCoefficient_eq {s : ℝ} (hs : Admissible s) :
    gridCoefficient s = 8/(1-separation s) := by
  have h₁ : 1-s ≠ 0 := by linarith only [hs.2.1]
  have h₂ : 1-2*s ≠ 0 := by linarith only [hs.2.1]
  have h₂' : 1-s*2 ≠ 0 := by linarith only [hs.2.1]
  have h₃ : 1-separation s ≠ 0 := (sub_pos.mpr (separation_lt_one hs)).ne'
  apply (eq_div_iff h₃).mpr
  unfold gridCoefficient separation
  field_simp [h₁, h₂, h₂']
  ring

theorem gridCoefficient_nonneg {s : ℝ} (hs₁ : s < 1/2) :
    0 ≤ gridCoefficient s := by
  unfold gridCoefficient
  exact div_nonneg (by linarith only [hs₁]) (by linarith only [hs₁])

theorem gridCoefficient_mono {s t : ℝ} (ht : t < 1/2) (hle : s ≤ t) :
    gridCoefficient s ≤ gridCoefficient t := by
  unfold gridCoefficient
  rw [div_le_div_iff₀ (by linarith only [ht, hle]) (by linarith only [ht])]
  nlinarith only [hle]

theorem deficitCoefficient_pos {s : ℝ} (hs : Admissible s) : 0 < deficitCoefficient s := by
  unfold deficitCoefficient
  apply sub_pos.mpr
  apply (lt_div_iff₀ hs.1).mpr
  linarith only [hs.2.1]

end Green88.MatchedComparison
