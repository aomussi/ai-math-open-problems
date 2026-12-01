module

public import Green88.ScaleWeightCertificate
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Green88.MatchedComparison

open Finset
open scoped BigOperators

noncomputable def clippedWeight (B x : ℝ) : ℝ := max 0 (1-B*(x-1))

theorem clipped_nonneg (B x : ℝ) : 0 ≤ clippedWeight B x := le_max_left _ _

theorem clipped_antitone {B : ℝ} (hB : 0 ≤ B) : Antitone (clippedWeight B) := by
  intro x y h
  unfold clippedWeight
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) hB) 1)

theorem clipped_one {B : ℝ} : clippedWeight B 1 = 1 := by norm_num [clippedWeight]

theorem base_deficit_pos : 0 < deficitCoefficient baseParam := by
  norm_num [deficit_base,numerator,denominator]

def scaleNode (m i : ℕ) : ℕ := (scaleFactor + denominator*i)*m

theorem scaleNode_zero (m : ℕ) : scaleNode m 0 = scaleFactor*m := by simp [scaleNode]

private theorem scaleNode_succ (m i : ℕ) : scaleNode m (i+1) = scaleNode m i + denominator*m := by
  unfold scaleNode
  ring

theorem scaleNode_mono (m : ℕ) : Monotone (scaleNode m) := by
  intro a b h
  unfold scaleNode
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

theorem scaleNode_pos {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < scaleNode m i :=
  Nat.mul_pos (Nat.add_pos_left (by decide) _) hm

theorem sampleHeight_nonneg {i : ℕ} (hi : i ≤ samples) : 0 ≤ sampleHeight i := by
  unfold sampleHeight
  apply sub_nonneg.mpr
  exact (div_le_one (by norm_num [samples] : (0 : ℝ) < samples)).mpr (by exact_mod_cast hi)

private theorem sampleHeight_le_one (i : ℕ) : sampleHeight i ≤ 1 :=
  sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem weight_at_node {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ samples) :
    clippedWeight (deficitCoefficient baseParam) ((scaleNode m i : ℝ)/(scaleNode m 0 : ℝ)) =
      sampleHeight i := by
  have hₘ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : 1-deficitCoefficient baseParam *
      ((scaleNode m i : ℝ)/(scaleNode m 0 : ℝ)-1) = sampleHeight i := by
    rw [deficit_base,scaleNode_zero]
    norm_num [scaleNode,scaleFactor,numerator,denominator,samples,sampleHeight,Nat.cast_mul,Nat.cast_add]
    field_simp [hₘ]
    ring
  unfold clippedWeight
  rw [h,max_eq_right (sampleHeight_nonneg hi)]

private theorem sample_step {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (denominator*m : ℕ) * (sampleHeight i / (scaleNode m i : ℝ)) = sampleWeight i := by
  have hₘ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpos : (0 : ℝ) < (scaleFactor : ℝ)+(denominator : ℝ)*i := by
    norm_num [scaleFactor,numerator,denominator,samples]
    positivity
  rw [sampleWeight,deficit_base]
  simp only [scaleNode,scaleFactor,Nat.cast_mul,Nat.cast_add]
  norm_num [numerator,denominator,samples] at hpos ⊢
  field_simp [hₘ,hpos.ne']

private theorem sum_adjacent (f : ℕ → ℝ) (l : ℕ → ℕ) (hm : Monotone l) (n : ℕ) :
    (∑ j ∈ Ico (l 0) (l n), f j) =
      ∑ i ∈ range n, ∑ j ∈ Ico (l i) (l (i+1)), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, sum_Ico_consecutive f (hm (Nat.zero_le n)) (hm (Nat.le_succ n))]

noncomputable def pathWeight (B : ℝ) (j w : ℕ) : ℝ :=
  if w ≤ j then clippedWeight B ((j : ℝ)/(w : ℝ))/(j : ℝ) else 0

theorem pathWeight_nonneg (B : ℝ) (j w : ℕ) : 0 ≤ pathWeight B j w := by
  unfold pathWeight
  split
  · exact div_nonneg (clipped_nonneg _ _) (Nat.cast_nonneg _)
  · rfl

/-- Right endpoint evaluations in the normalized path scale give a
common lower bound for each path's total discrete weight. -/
theorem lower_path_weight {m M : ℕ} (hm : 0 < m) (hM : m ≤ M) :
    lowerWeight ≤ ∑ j ∈ Ico 1 (scaleNode M samples+1),
      pathWeight (deficitCoefficient baseParam) j (scaleNode m 0) := by
  let f (j : ℕ) := pathWeight (deficitCoefficient baseParam) j (scaleNode m 0)
  have h : lowerWeight ≤ ∑ j ∈ Ico (scaleNode m 0) (scaleNode m samples), f j := by
    rw [sum_adjacent f (scaleNode m) (scaleNode_mono m), lowerWeight]
    refine sum_le_sum fun i hi => ?_
    have hi' := (mem_range.mp hi)
    have hmain (j : ℕ) (hj : j ∈ Ico (scaleNode m i) (scaleNode m (i+1))) :
        sampleHeight (i+1)/(scaleNode m (i+1) : ℝ) ≤ f j := by
      have hj' := mem_Ico.mp hj
      have hjw := (scaleNode_mono m (Nat.zero_le i)).trans hj'.1
      rw [show f j = _ from ite_eq_left hjw, ← weight_at_node hm (by omega : i+1 ≤ samples)]
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (scaleNode_pos hm i).trans_le hj'.1
      have hnpos : (0 : ℝ) < scaleNode m (i+1) := by exact_mod_cast scaleNode_pos hm (i+1)
      have hle : (j : ℝ) ≤ scaleNode m (i+1) := by exact_mod_cast hj'.2.le
      have hdiv := div_le_div_of_nonneg_right hle (Nat.cast_nonneg (scaleNode m 0) : (0 : ℝ) ≤ _)
      have hh := clipped_antitone base_deficit_pos.le hdiv
      apply (div_le_div_iff₀ hnpos hjpos).mpr
      exact mul_le_mul hh hle (Nat.cast_nonneg _) (clipped_nonneg _ _)
    have hs := sum_le_sum hmain
    have hcard : (Ico (scaleNode m i) (scaleNode m (i+1))).card = denominator*m := by
      rw [Nat.card_Ico,scaleNode_succ m i,Nat.add_sub_cancel_left]
    simp only [sum_const,nsmul_eq_mul,hcard] at hs
    rw [sample_step hm (i+1)] at hs
    exact hs
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => pathWeight_nonneg _ _ _))
  refine Ico_subset_Ico (scaleNode_pos hm 0) ?_
  exact (Nat.mul_le_mul_left (scaleFactor+denominator*samples) hM).trans (Nat.le_succ _)

/-- Left endpoint evaluations bound the part of the sum beyond the
largest deletion level. -/
theorem upper_tail_weight {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ Ico (scaleNode m 0+1) (scaleNode m samples+1),
      gridCoefficient (baseParam * clippedWeight (deficitCoefficient baseParam)
        ((j : ℝ)/(scaleNode m 0 : ℝ))) *
        (clippedWeight (deficitCoefficient baseParam) ((j : ℝ)/(scaleNode m 0 : ℝ))/(j : ℝ)))
      ≤ upperWeight := by
  let t (j : ℕ) := clippedWeight (deficitCoefficient baseParam) ((j : ℝ)/(scaleNode m 0 : ℝ))
  let f (j : ℕ) := gridCoefficient (baseParam*t j) * (t j/(j : ℝ))
  have hv := base_admissible.1.le
  change (∑ j ∈ Ico _ _, f j) ≤ upperWeight
  rw [sum_adjacent f (fun i => scaleNode m i+1) (fun _ _ h => Nat.succ_le_succ (scaleNode_mono m h)),
    upperWeight]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_range.mp hi)
  have he (j : ℕ) (hj : j ∈ Ico (scaleNode m i+1) (scaleNode m (i+1)+1)) :
      f j ≤ gridCoefficient (baseParam*sampleHeight i) * (sampleHeight i/(scaleNode m i : ℝ)) := by
    have hle : (scaleNode m i : ℝ) ≤ j := by exact_mod_cast (Nat.le_succ _).trans (mem_Ico.mp hj).1
    have hmono : t j ≤ sampleHeight i := by
      rw [← weight_at_node hm hi'.le]
      exact clipped_antitone base_deficit_pos.le
        (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))
    have hpos : (0 : ℝ) < scaleNode m i := by exact_mod_cast scaleNode_pos hm i
    have hos : baseParam * sampleHeight i < 1/2 := by
      have hh := mul_le_mul_of_nonneg_left (sampleHeight_le_one i) hv
      linarith only [hh,base_admissible.2.1]
    have hq : t j/(j : ℝ) ≤ sampleHeight i/(scaleNode m i : ℝ) :=
      (div_le_div_iff₀ (hpos.trans_le hle) hpos).mpr
        (mul_le_mul hmono hle hpos.le (sampleHeight_nonneg hi'.le))
    exact mul_le_mul (gridCoefficient_mono hos (mul_le_mul_of_nonneg_left hmono hv)) hq
      (div_nonneg (clipped_nonneg _ _) (Nat.cast_nonneg _)) (gridCoefficient_nonneg hos)
  have ht := sum_le_sum he
  have hcard : (Ico (scaleNode m i+1) (scaleNode m (i+1)+1)).card = denominator*m := by
    rw [Nat.card_Ico,Nat.add_sub_add_right,scaleNode_succ m i,Nat.add_sub_cancel_left]
  simp only [sum_const,nsmul_eq_mul,hcard] at ht
  rw [← mul_left_comm, sample_step hm i] at ht
  exact ht

theorem clipped_rescale {x w : ℝ} (hw : 0 < w)
    (ht : 0 < clippedWeight (deficitCoefficient baseParam) x) :
    let t := clippedWeight (deficitCoefficient baseParam) x
    clippedWeight (deficitCoefficient baseParam) (x/w) =
      t * clippedWeight (deficitCoefficient (baseParam*t)) (1/w) := by
  let B := deficitCoefficient baseParam
  let t := clippedWeight B x
  have htpos : 0 < t := ht
  have hreal : t = 1-B*(x-1) := by
    have hp : 0 ≤ 1-B*(x-1) := by
      by_contra! h
      change 0 < max 0 (1-B*(x-1)) at htpos
      rw [max_eq_left h.le] at htpos
      exact (lt_irrefl _ htpos)
    exact max_eq_right hp
  have hn : baseParam ≠ 0 := base_admissible.1.ne'
  have he : t * deficitCoefficient (baseParam*t) = B*x := by
    have h : t * deficitCoefficient (baseParam*t) = (B+1)-t := by
      dsimp [B,deficitCoefficient]
      field_simp [hn,htpos.ne']
      ring
    rw [h,hreal]
    ring
  change clippedWeight B (x/w) = t * clippedWeight (deficitCoefficient (baseParam*t)) (1/w)
  unfold clippedWeight
  rw [mul_max_of_nonneg _ _ htpos.le, mul_zero]
  congr 1
  have hprod : t * (1-deficitCoefficient (baseParam*t)*(1/w-1)) =
      t - (B*x)*(1/w-1) := by
    rw [mul_sub t 1, mul_one, ← mul_assoc, he]
  rw [hprod,hreal]
  field_simp [hw.ne']
  ring

end Green88.MatchedComparison
