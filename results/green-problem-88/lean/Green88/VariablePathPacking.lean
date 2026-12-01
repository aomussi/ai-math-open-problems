module

public import Green88.MatchedPacking
public import Green88.PathPruning

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath VariablePathClock MatchedComparison
open scoped BigOperators

/-- The improved packing estimate for a vertex-disjoint family in a
color-deleted digraph. The constituent paths can have different lengths. -/
theorem pack_disjoint_paths {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    (n : Fin 3 → ℕ) (i : Fin 3) (U : Finset V)
    (hb : ∀ j, PathBoundOn (T.avoid j) U (n j))
    (F : Finset (List V)) (hF : ∀ p ∈ F, DirectedPath (T.avoid i) p ∧ p.toFinset ⊆ U)
    (hdis : (F : Set (List V)).PairwiseDisjoint List.toFinset)
    {s : ℝ} (hs : Admissible s) :
    ((∑ p ∈ F, p.length : ℕ) : ℝ) ≤ gridCoefficient s * (boxMaximum n : ℝ) +
      deficitCoefficient s * (((∑ p ∈ F, (n i-p.length)) : ℕ) : ℝ) := by
  classical
  let len (p : F) := p.val.length
  let V' := Vertex F len
  let point (v : V') : V := v.1.val[v.2.val]'v.2.isLt
  have mem (v : V') : point v ∈ v.1.val := List.getElem_mem _
  have point_in_U (v : V') : point v ∈ U :=
    (hF _ v.1.prop).2 (List.mem_toFinset.mpr (mem v))
  have inj : Function.Injective point := by
    intro u v he
    have hr : u.1 = v.1 := by
      by_contra hn
      have hd := hdis u.1.prop v.1.prop (fun h => hn (Subtype.ext h))
      exact (Finset.disjoint_left.mp hd) (List.mem_toFinset.mpr (mem u))
        (List.mem_toFinset.mpr (he.symm ▸ mem v))
    rcases u with ⟨p,j⟩
    rcases v with ⟨q,k⟩
    change p = q at hr
    subst q
    exact congrArg (Sigma.mk p) (Fin.ext ((List.Nodup.getElem_inj (hF _ p.prop).1.1).mp he))
  let G : ColoredTournament V' :=
    ⟨fun u v => T.edge (point u) (point v), fun u v => T.color (point u) (point v),
      fun u v h => T.total _ _ (inj.ne h), fun u v => T.asymm _ _⟩
  have cap (j : Fin 3) : PathBound (G.avoid j) (n j) := by
    intro p hp
    have h := hb j (p.map point)
      ⟨hp.1.map inj, (List.isChain_map _).mpr hp.2⟩
      (fun a ha => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact point_in_U v)
    simpa using h
  have steps : Steps (G.avoid i) := by
    intro r j hj
    exact List.isChain_iff_getElem.mp (hF _ r.prop).1.2 j hj
  let e := Equiv.swap i (0 : Fin 3)
  have hzero : e.symm 0 = i := by simp [e]
  have hstep : Steps ((G.recolor e).avoid 0) := by
    rw [avoid_recolor, hzero]
    exact steps
  have he (j : Fin 3) : PathBound ((G.recolor e).avoid j) (n (e.symm j)) := by
    rw [avoid_recolor]
    exact cap _
  have hpack := pack_matched_paths_zero (G.recolor e) (fun j => n (e.symm j)) he hstep hs
  rw [boxMaximum_permute, Fintype.card_sigma] at hpack
  simp only [Fintype.card_fin, hzero] at hpack
  have hl : (∑ p : F, len p) = ∑ p ∈ F, p.length :=
    Finset.sum_coe_sort F (fun p => p.length)
  have hd : (∑ p : F, (n i-len p)) = ∑ p ∈ F, (n i-p.length) :=
    Finset.sum_coe_sort F (fun p => n i-p.length)
  rwa [hl,hd] at hpack

end Green88.ColoredTournament
