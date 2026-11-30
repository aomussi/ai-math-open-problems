module

public import Green88.ExtremalFunctions
public import Green88.IntervalStretch

@[expose] public section

namespace Green88

open DirectedPath

private theorem slab_bound {S : Finset (Fin 3 → ℕ)} {A n : ℕ}
    (hn : 0 < n) (hS : PairwiseComparable S) (hr : InRectangle ![A*n,n,n] S) :
    S.card ≤ A * gridMaximum n := by
  classical
  let level (p : Fin 3 → ℕ) := p 0 / n
  let slab (j : ℕ) := S.filter fun p => level p = j
  let shift (p : Fin 3 → ℕ) : Fin 3 → ℕ := ![p 0 % n, p 1, p 2]
  have sameLevel {p q : Fin 3 → ℕ} (h : level p = level q) (i : Fin 3) :
      shift p i < shift q i ↔ p i < q i := by
    fin_cases i
    · change p 0 % n < q 0 % n ↔ p 0 < q 0
      have hp := Nat.div_add_mod (p 0) n
      have hq := Nat.div_add_mod (q 0) n
      change p 0 / n = q 0 / n at h
      rw [h] at hp
      omega
    · rfl
    · rfl
  have bound (j : ℕ) : (slab j).card ≤ gridMaximum n := by
    have strict {p q : Fin 3 → ℕ} (hp : p ∈ slab j) (hq : q ∈ slab j) (i : Fin 3) :
        shift p i < shift q i ↔ p i < q i :=
      sameLevel ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) i
    have comp {p q : Fin 3 → ℕ} (hp : p ∈ slab j) (hq : q ∈ slab j) (hn : p ≠ q) :
        Comparable (shift p) (shift q) := by
      rcases hS (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn with
        ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
      · exact Or.inl ⟨i, j, hij, (strict hp hq i).mpr hi, (strict hp hq j).mpr hj⟩
      · exact Or.inr ⟨i, j, hij, (strict hq hp i).mpr hi, (strict hq hp j).mpr hj⟩
    have hcard : ((slab j).image shift).card = (slab j).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      apply Classical.byContradiction
      intro hab
      have hc := comp ha hb hab
      rw [h] at hc
      rcases hc with ⟨i, _, _, hi, _⟩ | ⟨i, _, _, hi, _⟩ <;> exact lt_irrefl _ hi
    apply le_boxMaximum (r := fun _ => n)
    refine ⟨(slab j).image shift, ?_, ?_, hcard⟩
    · intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact comp ha hb (fun he => hne (congrArg shift he))
    · intro x hx i
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have ha' := (Finset.mem_filter.mp ha).1
      fin_cases i
      · exact Nat.mod_lt _ hn
      · exact hr a ha' 1
      · exact hr a ha' 2
  have sum : S.card = ∑ j ∈ Finset.range A, (slab j).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := level)
    intro p hp
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (by simpa [Nat.mul_comm] using hr p hp 0))
  calc
    S.card = ∑ j ∈ Finset.range A, (slab j).card := sum
    _ ≤ ∑ _j ∈ Finset.range A, gridMaximum n := Finset.sum_le_sum (fun j _ => bound j)
    _ = A * gridMaximum n := by simp

namespace ColoredTournament

/-- Keep at least three quarters of the vertices and embed them in a
2-comparable rectangle. The logarithmic enlargement affects one side. -/
theorem one_coordinate_embedding {m : ℕ} (T : ColoredTournament (Fin m)) (hm : 0 < m)
    (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i)) :
    ∃ S : Finset (Fin 3 → ℕ), PairwiseComparable S ∧
      InRectangle ![intervalStretch m * n 0,n 1,n 2] S ∧ 3 * m ≤ 4 * S.card := by
  have hu : (Finset.univ : Finset (Fin m)).card = m := by simp
  obtain ⟨w, J, _, hcard⟩ := DirectedPath.stretch
    (s := (Finset.univ : Finset (Fin m))) (by simpa only [hu] using hm) (hb 0)
  rw [hu] at J hcard
  obtain ⟨S, hS, hr, hs⟩ := J.comparable_rectangle T
    (T.induced_path_bound w 1 (hb 1)) (T.induced_path_bound w 2 (hb 2))
  exact ⟨S, hS, hr, hs ▸ hcard⟩

/-- Finite-size comparison for the extremal functions of the paper. -/
theorem finite_size_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      gridMaximum n ≤ tournamentMaximum n ∧
      (tournamentMaximum n : ℝ) ≤ C * Real.log (2 * (n : ℝ)) * gridMaximum n := by
  refine ⟨1400, by norm_num, ?_⟩
  intro n hn
  refine ⟨gridMaximum_le_tournamentMaximum n, ?_⟩
  let m := tournamentMaximum n
  have hm : 0 < m := hn.trans ((le_gridMaximum n).trans (gridMaximum_le_tournamentMaximum n))
  obtain ⟨T, hT⟩ := tournamentMaximum_attained n
  obtain ⟨S, hS, hr, hc⟩ := T.one_coordinate_embedding hm (fun _ => n)
    ((T.maxPathLength_le_iff).mp hT)
  have hp : S.card ≤ intervalStretch m * gridMaximum n := slab_bound hn hS hr
  have hfin : 3 * m ≤ 4 * (intervalStretch m * gridMaximum n) :=
    hc.trans (Nat.mul_le_mul_left _ hp)
  have hfin' : (3 : ℝ) * m ≤ 4 * ((intervalStretch m : ℝ) * gridMaximum n) := by exact_mod_cast hfin
  have hmn : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast tournamentMaximum_square n
  have hcmp : 2 * (m : ℝ) ≤ (2 * (n : ℝ)) ^ (2 : ℕ) := by nlinarith
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_log (by positivity : 0 < 2 * (m : ℝ)) hcmp
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hstretch : (intervalStretch m : ℝ) ≤ 1028 * Real.log (2 * (n : ℝ)) :=
    (intervalStretch_le hm).trans (by linarith)
  have hle := mul_le_mul_of_nonneg_right hstretch (Nat.cast_nonneg (gridMaximum n) : (0 : ℝ) ≤ _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog' : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hfactor : 0 ≤ Real.log (2 * (n : ℝ)) * gridMaximum n := mul_nonneg hlog' (by positivity)
  change (m : ℝ) ≤ _
  nlinarith only [hfin', hle, hfactor]

end ColoredTournament
end Green88
