module

public import Green88.TournamentStrict

@[expose] public section

namespace Green88

open DirectedPath

/-- The set sizes realized by pairwise 2-comparable points in the given box. -/
def BoxSize (r : Fin 3 → ℕ) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin 3 → ℕ), PairwiseComparable S ∧ InRectangle r S ∧ S.card = m

private theorem boxSize_le {r : Fin 3 → ℕ} {m : ℕ} (h : BoxSize r m) : m ≤ r 0 * r 1 := by
  obtain ⟨S, hc, hr, rfl⟩ := h
  exact card_le_two_sides hc hr (by decide : (0 : Fin 3) ≠ 1)

/-- `M(r,s,t)`, the maximum 2-comparable set size in a rectangular grid. -/
noncomputable def boxMaximum (r : Fin 3 → ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (BoxSize r) (r 0 * r 1)

theorem boxMaximum_attained (r : Fin 3 → ℕ) : BoxSize r (boxMaximum r) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) ⟨∅, by simp [PairwiseComparable],
    by simp [InRectangle], rfl⟩

theorem le_boxMaximum {r : Fin 3 → ℕ} {m : ℕ} (h : BoxSize r m) : m ≤ boxMaximum r := by
  classical
  exact Nat.le_findGreatest (boxSize_le h) h

theorem boxMaximum_mono {r s : Fin 3 → ℕ} (h : ∀ i, r i ≤ s i) :
    boxMaximum r ≤ boxMaximum s := by
  obtain ⟨S, hc, hr, he⟩ := boxMaximum_attained r
  exact le_boxMaximum ⟨S, hc, fun x hx i => (hr x hx i).trans_le (h i), he⟩

theorem boxMaximum_mul (r s : Fin 3 → ℕ) :
    boxMaximum r * boxMaximum s ≤ boxMaximum (fun i => r i * s i) := by
  obtain ⟨S, hS, hr, hcard⟩ := boxMaximum_attained r
  obtain ⟨T, hT, hs, hcard'⟩ := boxMaximum_attained s
  obtain ⟨U, hU, hb, hu⟩ := tensor_rectangle hS hT hr hs
  exact le_boxMaximum ⟨U, hU, hb, by rw [hu, hcard, hcard']⟩

/-- `G(n)`, the maximum number of points in the cube of side length `n`. -/
noncomputable def gridMaximum (n : ℕ) : ℕ := boxMaximum (fun _ => n)

theorem gridMaximum_mono : Monotone gridMaximum :=
  fun _ _ h => boxMaximum_mono (fun _ => h)

theorem gridMaximum_mul (n m : ℕ) :
    gridMaximum n * gridMaximum m ≤ gridMaximum (n * m) := boxMaximum_mul _ _

theorem gridMaximum_square (n : ℕ) : gridMaximum n ≤ n ^ 2 := by
  simpa [gridMaximum, pow_two] using boxSize_le (boxMaximum_attained (fun _ => n))

theorem le_gridMaximum (n : ℕ) : n ≤ gridMaximum n := by
  let emb : ℕ ↪ (Fin 3 → ℕ) := ⟨fun x _ => x, fun _ _ he => congrFun he 0⟩
  apply le_boxMaximum (r := fun _ => n)
  refine ⟨(Finset.range n).map emb, ?_, ?_, by simp⟩
  · intro x hx y hy hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hy
    rcases lt_or_gt_of_ne (fun he => hne (congrArg emb he) : p ≠ q) with h | h
    · exact Or.inl ⟨0, 1, by decide, h, h⟩
    · exact Or.inr ⟨0, 1, by decide, h, h⟩
  · intro x hx i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mp hp

@[simp] theorem gridMaximum_one : gridMaximum 1 = 1 :=
  le_antisymm (by simpa using gridMaximum_square 1) (le_gridMaximum 1)

@[simp] theorem gridMaximum_zero : gridMaximum 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using gridMaximum_square 0)

theorem gridMaximum_pow (n k : ℕ) : gridMaximum n ^ k ≤ gridMaximum (n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ] using
      (Nat.mul_le_mul_right (gridMaximum n) ih).trans (gridMaximum_mul (n ^ k) n)

private theorem boxSize_permute {r : Fin 3 → ℕ} {m : ℕ} (h : BoxSize r m) (e : Fin 3 ≃ Fin 3) :
    BoxSize (fun i => r (e i)) m := by
  obtain ⟨S, hS, hr, hm⟩ := h
  let f : (Fin 3 → ℕ) ↪ (Fin 3 → ℕ) :=
    ⟨fun p i => p (e i), fun p q hpq =>
      funext fun i => by simpa using congrFun hpq (e.symm i)⟩
  refine ⟨S.map f, ?_, ?_, by simpa using hm⟩
  · intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
    have shift {p q : Fin 3 → ℕ} (h : TwoLess p q) : TwoLess (f p) (f q) := by
      obtain ⟨i, j, hij, hi, hj⟩ := h
      refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, ?_, ?_⟩
      · change p (e (e.symm i)) < q (e (e.symm i))
        simpa using hi
      · change p (e (e.symm j)) < q (e (e.symm j))
        simpa using hj
    exact (hS hp hq (fun eq => hne (congrArg f eq))).imp shift shift
  · intro x hx i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    exact hr p hp (e i)

/-- Permuting the three axes preserves the extremal size of a box. -/
theorem boxMaximum_permute (r : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3) :
    boxMaximum (fun i => r (e i)) = boxMaximum r := by
  refine le_antisymm ?_ (le_boxMaximum (boxSize_permute (boxMaximum_attained r) e))
  simpa only [Equiv.apply_symm_apply] using
    le_boxMaximum (boxSize_permute (boxMaximum_attained (fun i => r (e i))) e.symm)

/-- Three lexicographic products with cyclically permuted axes yield a cube. -/
theorem boxMaximum_cube_le (r : Fin 3 → ℕ) :
    boxMaximum r ^ 3 ≤ gridMaximum (volume r) := by
  let e : Fin 3 ≃ Fin 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  let s : Fin 3 → ℕ := fun i => r (e i)
  let t : Fin 3 → ℕ := fun i => r (e.symm i)
  have hs := le_boxMaximum (boxSize_permute (boxMaximum_attained r) e)
  have ht := le_boxMaximum (boxSize_permute (boxMaximum_attained r) e.symm)
  have hvol : ∀ i : Fin 3, r i * s i * t i = volume r := by
    intro i
    fin_cases i <;>
      simp [s, t, e, Equiv.swap_apply_def, volume, Fin.prod_univ_three] <;> ring
  have hleft : boxMaximum r ^ 3 ≤ boxMaximum (fun i => r i * s i) * boxMaximum t := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hs).trans (boxMaximum_mul r s)) ht
  have h := hleft.trans (boxMaximum_mul (fun i => r i * s i) t)
  change boxMaximum r ^ 3 ≤ boxMaximum (fun _ => volume r)
  simpa only [hvol] using h

namespace ColoredTournament

theorem maxPathLength_le_iff {V : Type*} [Fintype V] (T : ColoredTournament V) {n : ℕ} :
    T.maxPathLength ≤ n ↔ ∀ i, PathBound (T.avoid i) n := by
  constructor
  · intro h i p hp
    exact ((longest_bound (T.avoid i) p hp).trans (T.pathLength_le_max i)).trans h
  · intro h
    exact Finset.sup_le fun i _ => DirectedPath.longest_le (h i)

private def orderedTournament (m : ℕ) : ColoredTournament (Fin m) :=
  ⟨(· < ·), fun _ _ => 0, fun _ _ => lt_or_gt_of_ne, fun _ _ => lt_asymm⟩

private theorem cap_by_order {m : ℕ} (T : ColoredTournament (Fin m)) : T.maxPathLength ≤ m :=
  (T.maxPathLength_le_iff).mpr fun i p hp => by simpa using hp.1.length_le_card

/-- Tournament orders for which each of the three deletion digraphs has
all simple path lengths at most `n`. -/
def Feasible (n m : ℕ) : Prop :=
  ∃ T : ColoredTournament (Fin m), T.maxPathLength ≤ n

theorem feasible_self (m : ℕ) : Feasible m m :=
  ⟨orderedTournament m, cap_by_order _⟩

theorem feasible_zero (n : ℕ) : Feasible n 0 :=
  ⟨orderedTournament 0, (cap_by_order _).trans (Nat.zero_le n)⟩

theorem Feasible.mono_cap {n n' m : ℕ} (h : Feasible n m) (hn : n ≤ n') : Feasible n' m := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.trans hn⟩

theorem Feasible.mono_order {n m k : ℕ} (h : Feasible n m) (hk : k ≤ m) : Feasible n k := by
  obtain ⟨T, hT⟩ := h
  let inj : Fin k ↪ Fin m := Fin.castLEEmb hk
  let U : ColoredTournament (Fin k) :=
    ⟨fun u v => T.edge (inj u) (inj v), fun u v => T.color (inj u) (inj v),
      fun _ _ hne => T.total _ _ (inj.injective.ne hne), fun _ _ => T.asymm _ _⟩
  refine ⟨U, (U.maxPathLength_le_iff).mpr ?_⟩
  intro i p hp
  have hmap : DirectedPath (T.avoid i) (p.map inj) :=
    ⟨hp.1.map inj.injective, (List.isChain_map inj).mpr hp.2⟩
  simpa using T.maxPathLength_le_iff.mp hT i _ hmap

theorem Feasible.le_square {n m : ℕ} (h : Feasible n m) : m ≤ n ^ 2 := by
  obtain ⟨T, hT⟩ := h
  by_cases hn : 1 < n
  · exact (T.card_lt_path_square hn ((T.maxPathLength_le_iff).mp hT)).le
  by_cases hm : 1 < m
  · exact (not_lt_of_ge ((T.two_le_maxPathLength hm).trans hT) (by omega)).elim
  have hn' : m ≤ n := by
    by_cases hp : 0 < m
    · have h := (T.maxPathLength_pos hp).trans_le hT
      omega
    · omega
  have h : n ^ 2 = n := by
    have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl <;> decide
  simpa only [h] using hn'

/-- `H(n)`, the largest order with all three simple path lengths bounded by `n`. -/
noncomputable def tournamentMaximum (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Feasible n) (n ^ 2)

theorem tournamentMaximum_attained (n : ℕ) : Feasible n (tournamentMaximum n) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (feasible_zero n)

theorem feasible_iff_le_tournamentMaximum {m n : ℕ} :
    Feasible n m ↔ m ≤ tournamentMaximum n := by
  classical
  exact ⟨fun h => Nat.le_findGreatest h.le_square h, (tournamentMaximum_attained n).mono_order⟩

theorem tournamentMaximum_square (n : ℕ) : tournamentMaximum n ≤ n ^ 2 :=
  (tournamentMaximum_attained n).le_square

/-- `g(m)`, the minimum, over tournaments on `m` vertices, of the longest
simple directed path that avoids some color. -/
noncomputable def guaranteedPath (m : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, Feasible n m from ⟨m, feasible_self m⟩)

theorem guaranteedPath_attained (m : ℕ) : Feasible (guaranteedPath m) m := by
  classical
  exact Nat.find_spec (show ∃ n, Feasible n m from ⟨m, feasible_self m⟩)

theorem guaranteedPath_le_iff {m n : ℕ} :
    guaranteedPath m ≤ n ↔ Feasible n m := by
  classical
  exact ⟨(guaranteedPath_attained m).mono_cap,
    Nat.find_min' (show ∃ N, Feasible N m from ⟨m, feasible_self m⟩)⟩

theorem guaranteedPath_le_iff_le_tournamentMaximum {m n : ℕ} :
    guaranteedPath m ≤ n ↔ m ≤ tournamentMaximum n :=
  guaranteedPath_le_iff.trans feasible_iff_le_tournamentMaximum

theorem gridMaximum_le_tournamentMaximum (n : ℕ) : gridMaximum n ≤ tournamentMaximum n := by
  obtain ⟨T, _, hb⟩ := (grid_equivalence (gridMaximum n) (fun _ => n)).mpr (boxMaximum_attained _)
  exact feasible_iff_le_tournamentMaximum.mp ⟨T, (T.maxPathLength_le_iff).mpr hb⟩

end ColoredTournament
end Green88
