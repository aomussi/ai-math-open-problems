module

public import Green88.MatchedCoefficients
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Green88.MatchedComparison

open Finset
open scoped BigOperators

noncomputable def baseParam : ℝ := 209/780
def samples : ℕ := 2048
def numerator : ℕ := 1351
def denominator : ℕ := 209
def scaleFactor : ℕ := numerator*samples

theorem base_admissible : Admissible baseParam := by norm_num [baseParam,Admissible]

theorem deficit_base : deficitCoefficient baseParam = (numerator : ℝ)/denominator := by
  norm_num [baseParam,deficitCoefficient,numerator,denominator]

theorem grid_base : gridCoefficient baseParam = (2284 : ℝ)/181 := by
  norm_num [gridCoefficient,baseParam]

noncomputable def sampleHeight (i : ℕ) : ℝ := 1-(i : ℝ)/(samples : ℝ)
noncomputable def sampleWeight (i : ℕ) : ℝ :=
  sampleHeight i / (deficitCoefficient baseParam * (samples : ℝ) + i)

noncomputable def lowerWeight : ℝ := ∑ i ∈ range samples, sampleWeight (i+1)
noncomputable def upperWeight : ℝ :=
  ∑ i ∈ range samples, gridCoefficient (baseParam * sampleHeight i) * sampleWeight i

private def unit : ℕ := 10000000000
private def lowerNumer (i : ℕ) : ℕ := (samples-i)*denominator
private def lowerDenom (i : ℕ) : ℕ := samples*(scaleFactor+denominator*i)
private def upperNumer (i : ℕ) : ℕ :=
  lowerNumer i * (8*(780*samples-209*(samples-i)))
private def upperDenom (i : ℕ) : ℕ :=
  lowerDenom i * (780*samples-418*(samples-i))

private theorem sample_formula (i : ℕ) (hi : i ≤ samples) :
    sampleWeight i = (lowerNumer i : ℝ)/(lowerDenom i : ℝ) := by
  have hpos : (0 : ℝ) < samples := by norm_num [samples]
  have hden : (0 : ℝ) < (scaleFactor : ℝ) + (denominator : ℝ)*i := by
    norm_num [scaleFactor,numerator,samples,denominator]
    positivity
  simp only [sampleWeight,sampleHeight,deficit_base,lowerNumer,lowerDenom,scaleFactor,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub hi]
  have hd : (denominator : ℝ) ≠ 0 := by norm_num [denominator]
  have he : (numerator : ℝ) * (samples : ℝ) + (denominator : ℝ)*(i : ℝ) ≠ 0 := by
    simpa only [scaleFactor,Nat.cast_mul] using hden.ne'
  field_simp [hpos.ne', hd, he]

private theorem tail_sample_formula (i : ℕ) (hi : i ≤ samples) :
    gridCoefficient (baseParam * sampleHeight i) * sampleWeight i =
      (upperNumer i : ℝ)/(upperDenom i : ℝ) := by
  have hs : (0 : ℝ) < (samples : ℝ) := by norm_num [samples]
  have h₁ : 209 * (samples-i) ≤ 780*samples := by
    calc
      _ ≤ 209*samples := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have h₂ : 418 * (samples-i) ≤ 780*samples := by
    calc
      _ ≤ 418*samples := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hA : gridCoefficient (baseParam * sampleHeight i) =
      8*(780*(samples : ℝ)-209*((samples : ℝ)-(i : ℝ))) /
        (780*(samples : ℝ)-418*((samples : ℝ)-(i : ℝ))) := by
    unfold gridCoefficient baseParam sampleHeight
    have h₃ : (1-2*((209 : ℝ)/780*(1-(i : ℝ)/(samples : ℝ)))) ≠ 0 := by
      have h₀ : 0 ≤ (i : ℝ)/(samples : ℝ) := div_nonneg (Nat.cast_nonneg _) hs.le
      linarith only [h₀]
    have h₄ : (780 : ℝ)*(samples : ℝ)-418*((samples : ℝ)-(i : ℝ)) ≠ 0 := by
      have h₀ : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith only [h₀,hs]
    apply (div_eq_div_iff h₃ h₄).mpr
    field_simp [hs.ne']
    ring
  rw [hA, sample_formula i hi]
  simp only [upperNumer,upperDenom,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub hi,
    Nat.cast_ofNat,div_mul_div_comm]
  congr 1 <;> ring

private theorem le_exact_div {a b : ℕ} (hb : 0 < b) :
    (a/b : ℕ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

private theorem exact_div_le {a b : ℕ} (hb : 0 < b) :
    (a : ℝ)/(b : ℝ) ≤ (a/b+1 : ℕ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast (show a ≤ (a/b+1)*b by simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ a hb).le)

private theorem lower_den_pos (i : ℕ) : 0 < lowerDenom i := by
  simp only [lowerDenom]
  exact Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)

private theorem upper_den_pos (i : ℕ) : 0 < upperDenom i := by
  unfold upperDenom
  apply Nat.mul_pos (lower_den_pos i)
  apply Nat.sub_pos_of_lt
  calc
    _ ≤ 418*samples := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < _ := by decide

-- The divisions here are integer divisions. The lower sum is rounded
-- down term by term and the upper sum is rounded up.
private def lowerUnits : ℕ :=
  ∑ i ∈ range samples, unit*lowerNumer (i+1)/lowerDenom (i+1)

private def upperUnits : ℕ :=
  ∑ i ∈ range samples, (unit*upperNumer i/upperDenom i+1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem lowerUnits_value : lowerUnits = 736060968 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upperUnits_value : upperUnits = 7734691867 := by decide

private theorem lowerWeight_cert : (736060968 : ℝ)/10000000000 ≤ lowerWeight := by
  have hpositive : (0 : ℝ) < unit := by norm_num [unit]
  have hf (i : ℕ) (hi : i ∈ range samples) :
      (unit*lowerNumer (i+1)/lowerDenom (i+1) : ℕ) ≤ (unit : ℝ)*sampleWeight (i+1) := by
    rw [sample_formula (i+1) (by have := mem_range.mp hi; omega)]
    have hh := le_exact_div (a := unit*lowerNumer (i+1)) (lower_den_pos (i+1))
    simpa only [Nat.cast_mul, mul_div_assoc] using hh
  have h : (lowerUnits : ℝ) ≤ (unit : ℝ)*lowerWeight := by
    rw [lowerUnits,Nat.cast_sum,lowerWeight,mul_sum]
    exact sum_le_sum hf
  rw [lowerUnits_value] at h
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000000000)).mpr
  simpa [unit,mul_comm] using h

private theorem upperWeight_cert : upperWeight ≤ (7734691867 : ℝ)/10000000000 := by
  have hf (i : ℕ) (hi : i ∈ range samples) :
      (unit : ℝ)*(gridCoefficient (baseParam*sampleHeight i)*sampleWeight i) ≤
        (unit*upperNumer i/upperDenom i+1 : ℕ) := by
    rw [tail_sample_formula i (mem_range.mp hi).le]
    have hh := exact_div_le (a := unit*upperNumer i) (upper_den_pos i)
    simpa only [Nat.cast_mul, mul_div_assoc] using hh
  have h : (unit : ℝ)*upperWeight ≤ (upperUnits : ℝ) := by
    rw [upperUnits,Nat.cast_sum,upperWeight,mul_sum]
    exact sum_le_sum hf
  rw [upperUnits_value] at h
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000000000)).mpr
  simpa [unit,mul_comm] using h

theorem lowerWeight_pos : 0 < lowerWeight :=
  lt_of_lt_of_le (by norm_num) lowerWeight_cert

theorem certified_coefficient : 2*(gridCoefficient baseParam + upperWeight) ≤ 364*lowerWeight := by
  nlinarith only [grid_base,lowerWeight_cert,upperWeight_cert]

end Green88.MatchedComparison
