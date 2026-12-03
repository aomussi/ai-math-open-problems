module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Green88

open scoped BigOperators

private theorem inverse_cube_root_step {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ (-4 / 3 : ℝ) ≤
      3 * (x ^ (-1 / 3 : ℝ) - (x + 1) ^ (-1 / 3 : ℝ)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ : 0 < x + 1 := by positivity
  let a := x ^ (1 / 3 : ℝ)
  let b := (x + 1) ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hx₀ _
  have hb : 0 < b := Real.rpow_pos_of_pos hy₀ _
  have hab : a ≤ b := Real.rpow_le_rpow hx₀.le (by linarith) (by norm_num)
  have ha3 : a ^ 3 = x := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hb3 : b ^ 3 = x + 1 := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast hy₀.le]
    norm_num
  have hf : 1 ≤ (b - a) * (3 * b ^ 2) := by
    calc
      1 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by
        calc
          1 = b ^ 3 - a ^ 3 := by rw [ha3, hb3]; ring
          _ = _ := by ring
      _ ≤ _ := by
        have hba := mul_le_mul_of_nonneg_left hab hb.le
        have haa := pow_le_pow_left₀ ha.le hab 2
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
  have h : a ≤ 3 * b ^ 3 * (b - a) := by
    calc
      a ≤ b := hab
      _ = b * 1 := (mul_one b).symm
      _ ≤ b * ((b - a) * (3 * b ^ 2)) := mul_le_mul_of_nonneg_left hf hb.le
      _ = _ := by ring
  rw [show (-4 / 3 : ℝ) = -((1 / 3 : ℝ) * (4 : ℕ)) by norm_num,
    Real.rpow_neg hy₀.le, Real.rpow_mul_natCast hy₀.le,
    show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring,
    Real.rpow_neg hx₀.le, Real.rpow_neg hy₀.le]
  change (b ^ 4)⁻¹ ≤ 3 * (a⁻¹ - b⁻¹)
  field_simp [ha.ne', hb.ne']
  linarith only [h]

/-- When every subset has sublinear mass growth, the fourth powers on the line
have bounded sum. Removing a least-mass element gives the decreasing-rank estimate. -/
theorem line_fourth_moment {α : Type*} (E : Finset α) (m : α → ℝ)
    (hm : ∀ x, 0 ≤ m x) {θ : ℝ} (hθ : θ ≤ 2 / 3)
    (hsum : ∀ T ⊆ E, (∑ x ∈ T, m x) ≤ (T.card : ℝ) ^ θ) :
    (∑ x ∈ E, m x ^ 4) ≤ 4 := by
  classical
  have bound : ∀ T ⊆ E, T.Nonempty →
      (∑ x ∈ T, m x ^ 4) ≤ 4 - 3 * (T.card : ℝ) ^ (-1 / 3 : ℝ) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hTE hne
      obtain ⟨x, hx, hmin⟩ := T.exists_min_image m hne
      let U := T.erase x
      have hU : U ⊆ T := Finset.erase_subset _ _
      have hcard : (T.card : ℝ) = (U.card : ℝ) + 1 := by
        have he := Finset.card_erase_of_mem hx
        change U.card = T.card - 1 at he
        exact_mod_cast (show T.card = U.card + 1 by have := Finset.card_pos.mpr hne; omega)
      have hpos : 0 < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hmean : m x ≤ (T.card : ℝ) ^ (θ - 1) := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
        apply (le_div_iff₀ hpos).mpr
        calc
          m x * T.card = ∑ _y ∈ T, m x := by simp [nsmul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ T, m y := Finset.sum_le_sum fun y hy => hmin y hy
          _ ≤ (T.card : ℝ) ^ θ := hsum T hTE
      have hpow : m x ^ 4 ≤ (T.card : ℝ) ^ (-4 / 3 : ℝ) := by
        calc
          _ ≤ ((T.card : ℝ) ^ (θ - 1)) ^ (4 : ℕ) := pow_le_pow_left₀ (hm x) hmean 4
          _ = (T.card : ℝ) ^ ((θ - 1) * 4) := (Real.rpow_mul_natCast hpos.le _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Finset.card_pos.mpr hne) (by linarith)
      have hsplit : (∑ y ∈ T, m y ^ 4) = (∑ y ∈ U, m y ^ 4) + m x ^ 4 :=
        (Finset.sum_erase_add T (fun y => m y ^ 4) hx).symm
      obtain hu | hu := U.eq_empty_or_nonempty
      · simp [hu] at hcard
        rw [hsplit, hu, hcard]
        simpa [hcard, show (4 : ℝ) - 3 = 1 by norm_num] using hpow
      · have hrest := ih U (Finset.erase_ssubset hx) (hU.trans hTE) hu
        have hstep := inverse_cube_root_step
          (show (1 : ℝ) ≤ U.card by exact_mod_cast Finset.card_pos.mpr hu)
        rw [hcard] at hpow ⊢
        rw [hsplit]
        linarith only [hrest, hstep, hpow]
  obtain rfl | hE := E.eq_empty_or_nonempty
  · simp
  · refine (bound E Finset.Subset.rfl hE).trans ?_
    linarith only [Real.rpow_nonneg (Nat.cast_nonneg E.card) (-1 / 3 : ℝ)]

/-- The normalized box masses close the induction by interpolating moments of
orders two thirds and six. -/
theorem sum_of_two_moments {α : Type*} (E : Finset α) (m : α → ℝ)
    (hm : ∀ x, 0 ≤ m x) {K : ℝ} (hK : 0 ≤ K)
    (hlow : (∑ x ∈ E, m x ^ (2 / 3 : ℝ)) ≤ 2 * K)
    (hhigh : (∑ x ∈ E, m x ^ (6 : ℕ)) ≤ (2 * K) / (16 : ℝ) ^ (16 : ℕ)) :
    (∑ x ∈ E, m x) ≤ K / 8 := by
  have hpq : Real.HolderConjugate (16 / 15) 16 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := E)
    (f := fun x => m x ^ (5 / 8 : ℝ)) (g := fun x => m x ^ (3 / 8 : ℝ)) hpq
    (fun x _ => Real.rpow_nonneg (hm x) _) (fun x _ => Real.rpow_nonneg (hm x) _)
  have hprod (x : α) : m x ^ (5 / 8 : ℝ) * m x ^ (3 / 8 : ℝ) = m x := by
    rw [← Real.rpow_add' (hm x) (by norm_num : (5 / 8 : ℝ) + 3 / 8 ≠ 0)]
    norm_num
  have hlo (x : α) : (m x ^ (5 / 8 : ℝ)) ^ (16 / 15 : ℝ) = m x ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul (hm x)]
    congr 1
    norm_num
  have hhi (x : α) : (m x ^ (3 / 8 : ℝ)) ^ (16 : ℝ) = m x ^ (6 : ℕ) := by
    rw [← Real.rpow_mul (hm x), show (3 / 8 : ℝ) * 16 = (6 : ℕ) by norm_num, Real.rpow_natCast]
  simp_rw [hprod, hlo, hhi, show (1 : ℝ) / (16 / 15) = 15 / 16 by norm_num] at h
  have hunit : ((16 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) = 16 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  have hsum6 : 0 ≤ ∑ x ∈ E, m x ^ (6 : ℕ) := Finset.sum_nonneg fun x _ => by positivity
  have h2K : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  calc
    _ ≤ _ := h
    _ ≤ (2 * K) ^ (15 / 16 : ℝ) * ((2 * K) / (16 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hm x) _)
        hlow (by norm_num)) (Real.rpow_le_rpow hsum6 hhigh (by norm_num))
        (Real.rpow_nonneg hsum6 _) (Real.rpow_nonneg h2K _)
    _ = K / 8 := by
      rw [Real.div_rpow (by positivity) (by positivity), hunit, ← mul_div_assoc,
        ← Real.rpow_add' (by positivity) (by norm_num : (15 / 16 : ℝ) + 1 / 16 ≠ 0)]
      norm_num
      ring

end Green88
