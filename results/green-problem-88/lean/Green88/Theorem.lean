module

public import Green88.Induction
public import Green88.Qualitative
public import Green88.Tensor
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Green88

open scoped BigOperators

private def castTriple (n : ℕ) : (Fin 3 → Fin n) ↪ (Fin 3 → ℕ) where
  toFun x i := (x i).val
  inj' := fun _ _ e => funext fun i => Fin.ext (congrFun e i)

private theorem mapped_comparable {n : ℕ} {S : Finset (Fin 3 → Fin n)}
    (hS : PairwiseComparable S) : PairwiseComparable (S.map (castTriple n)) := by
  intro x hx y hy hne
  change x ∈ S.map (castTriple n) at hx
  change y ∈ S.map (castTriple n) at hy
  obtain ⟨p, hp, ep⟩ := Finset.mem_map.mp hx
  obtain ⟨q, hq, eq⟩ := Finset.mem_map.mp hy
  subst x
  subst y
  have hne' : p ≠ q := fun e => hne (congrArg (castTriple n) e)
  rcases hS hp hq hne' with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
  · exact Or.inl ⟨i, j, hij, hi, hj⟩
  · exact Or.inr ⟨i, j, hij, hi, hj⟩

/-- The power bound with coefficient one for rectangular grids. -/
theorem rectangular_exponent :
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 2 / 3 ∧ ∀ r (S : Finset (Fin 3 → ℕ)),
      PairwiseComparable S → InRectangle r S → (S.card : ℝ) ≤ (volume r : ℝ) ^ θ := by
  classical
  let μ : ℝ := 1 / (6 * (16 : ℝ) ^ (16 : ℕ))
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨K, hK⟩ := qualitative μ hμ
  let k := max K 4
  have hKk : K ≤ k := le_max_left _ _
  have h4k : 4 ≤ k := le_max_right _ _
  have hk : 2 ≤ k := (by decide : 2 ≤ 4).trans h4k
  let C : ℕ := ⌊μ * (k : ℝ) ^ 2⌋₊
  have hC (S : Finset (Fin 3 → Fin k)) (hS : PairwiseComparable S) : S.card ≤ C :=
    Nat.le_floor (hK k hKk S hS)
  have hCsmall : 12 * (C : ℝ) ≤ (2 * (k : ℝ) ^ 2) / (16 : ℝ) ^ (16 : ℕ) := by
    calc
      _ ≤ 12 * (μ * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ = _ := by dsimp [μ]; ring
  obtain ⟨θ, hθ, hθ', hpow⟩ := exists_exponent_at_scale h4k
  exact ⟨θ, hθ, hθ',
    remove_rectangular_prefactor (rectangular_moments hk hθ hθ' hpow hC hCsmall)⟩

theorem cube_power_of_rectangle {θ : ℝ}
    (hbound : ∀ r (S : Finset (Fin 3 → ℕ)), PairwiseComparable S → InRectangle r S →
      (S.card : ℝ) ≤ (volume r : ℝ) ^ θ)
    (n : ℕ) (S : Finset (Fin 3 → Fin n)) (hS : PairwiseComparable S) :
    (S.card : ℝ) ≤ (n : ℝ) ^ (3 * θ) := by
  let T := S.map (castTriple n)
  have hRect : InRectangle (fun _ => n) T := by
    intro x hx i
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact (z i).isLt
  have h := hbound _ T (mapped_comparable hS) hRect
  change ((S.map (castTriple n)).card : ℝ) ≤ (volume (fun _ => n) : ℝ) ^ θ at h
  rw [Finset.card_map, volume_cast, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n), Nat.cast_ofNat] at h
  exact h

/-- Ben Green's Problem 88. The exponent saving is uniform over all sizes and sets. -/
theorem green_88 :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      PairwiseComparable S → (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  obtain ⟨θ, _, hθ', hbound⟩ := rectangular_exponent
  refine ⟨2 - 3 * θ, by linarith, ?_⟩
  simpa only [show 2 - (2 - 3 * θ) = 3 * θ by ring] using cube_power_of_rectangle hbound

#print axioms rectangular_exponent
#print axioms green_88

end Green88
