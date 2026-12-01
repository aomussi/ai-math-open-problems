module

public import Green88.BoxConcatenation
public import Green88.PathSweep
public import Green88.MatchedCoefficients
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Green88.MatchedComparison

open Finset
open scoped BigOperators

private theorem triangular_sum (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range (n-1-i), g j) =
      ∑ j ∈ range n, ((n-1-j : ℕ) : ℝ)*g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have he : (∑ i ∈ range n, ∑ j ∈ range (n-(i+1)), g j) =
        ∑ i ∈ range n, ∑ j ∈ range (n-1-i), g j := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.sub_sub]
      congr 2
      omega
    rw [he,ih,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show n-i = (n-1-i)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

/-- A superadditive nonnegative sequence dominates the harmonic average
of its initial segment. -/
theorem harmonic_scale_bound (f : ℕ → ℝ) (hn : 0 ≤ f 0)
    (hs : ∀ i j, f i+f j ≤ f (i+j)) (N : ℕ) :
    (∑ j ∈ Ico 1 (N+1), f j/(j : ℝ)) ≤ f N := by
  let g (i : ℕ) := f (i+1)/(i+1 : ℕ)
  have hb (n : ℕ) : (∑ i ∈ range n, g i) ≤ f n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simpa
      have htot :
          (∑ i ∈ range (n+1), (f (i+1) + ∑ j ∈ range ((n+1)-1-i), g j)) =
            (n+1 : ℕ)*(∑ j ∈ range (n+1), g j) := by
        rw [sum_add_distrib,triangular_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hil : i ≤ n := by simpa using mem_range.mp hi
        simp only [Nat.add_sub_cancel, Nat.cast_sub hil]
        have h' : f (i+1) = (i+1 : ℕ)*g i := by
          unfold g
          field_simp [show (i+1 : ℕ) ≠ 0 by omega]
        rw [h']
        push_cast
        ring
      have hupper : (∑ i ∈ range (n+1), (f (i+1) + ∑ j ∈ range ((n+1)-1-i), g j)) ≤
          ∑ _i ∈ range (n+1), f (n+1) := by
        refine sum_le_sum fun i hi => ?_
        have hil : i ≤ n := by simpa using mem_range.mp hi
        calc
          _ ≤ f (i+1) + f ((n+1)-1-i) :=
            add_le_add le_rfl (ih ((n+1)-1-i) (by omega))
          _ ≤ _ := by simpa only [show (i+1)+((n+1)-1-i) = n+1 by omega] using hs (i+1) ((n+1)-1-i)
      rw [htot] at hupper
      simp only [sum_const,nsmul_eq_mul,card_range] at hupper
      exact le_of_mul_le_mul_left hupper (by exact_mod_cast Nat.succ_pos n)
  have he : (∑ j ∈ Ico 1 (N+1), f j/(j : ℝ)) = ∑ i ∈ range N, g i := by
    rw [← show (∑ i ∈ Ico 0 N, g i) = ∑ i ∈ range N, g i by rw [Nat.Ico_zero_eq_range]]
    simpa only [zero_add,g,Nat.add_comm 1] using
      (Finset.sum_Ico_add (fun j : ℕ => f j/(j : ℝ)) 0 N 1).symm
  rw [he]
  exact hb N

theorem grid_harmonic_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    (∑ j ∈ Ico 1 (N+1), (boxMaximum (ColoredTournament.sweepCaps a b c j) : ℝ)/(j : ℝ))
      ≤ (boxMaximum (ColoredTournament.sweepCaps a b c N) : ℝ) := by
  apply harmonic_scale_bound (fun j => (boxMaximum (ColoredTournament.sweepCaps a b c j) : ℝ))
    (Nat.cast_nonneg _)
  intro i j
  have hdiv (d : ℕ) (hd : 0 < d) : i/d+j/d ≤ (i+j)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₁ : boxMaximum ![i/a,i/b,c]+boxMaximum ![j/a,j/b,c] ≤
      boxMaximum ![i/a+j/a,i/b+j/b,c] := boxMaximum_append_two _ _ _ _ _
  have h₂ : boxMaximum ![i/a+j/a,i/b+j/b,c] ≤
      boxMaximum (ColoredTournament.sweepCaps a b c (i+j)) := by
    apply boxMaximum_mono
    intro k
    fin_cases k
    · exact hdiv a ha
    · exact hdiv b hb
    · exact le_rfl
  exact_mod_cast h₁.trans h₂

end Green88.MatchedComparison
