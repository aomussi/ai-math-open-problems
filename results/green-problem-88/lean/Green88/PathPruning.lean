module

public import Green88.PathPacking

@[expose] public section

namespace Green88

open Finset
open scoped BigOperators

namespace DirectedPath

/-- Bound the lengths of paths all of whose vertices lie in a specified set. -/
def PathBoundOn {V : Type*} (E : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
  ∀ p, DirectedPath E p → (∀ v ∈ p, v ∈ s) → p.length ≤ k

theorem PathBoundOn.mono {V : Type*} {E : V → V → Prop} {s t : Finset V} {k : ℕ}
    (h : PathBoundOn E t k) (hsub : s ⊆ t) : PathBoundOn E s k :=
  fun p hp hin => h p hp (fun v hv => hsub (hin v hv))

theorem PathBoundOn.empty_of_zero {V : Type*} {E : V → V → Prop} {s : Finset V}
    (h : PathBoundOn E s 0) : s = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx⟩
  have hh := h [x] (by simp [DirectedPath]) (by simpa using hx)
  simp at hh

variable {V : Type*} [DecidableEq V] {E : V → V → Prop}

/-- A disjoint family of paths selected at a single length. -/
structure PathFamily (E : V → V → Prop) (s : Finset V)
    (length : ℕ) (F : Finset (List V)) : Prop where
  valid : ∀ p ∈ F, DirectedPath E p ∧ p.length = length ∧ p.toFinset ⊆ s
  disjoint : (F : Set (List V)).PairwiseDisjoint List.toFinset

/-- Remove paths of the chosen length until the remainder has a smaller cap. -/
theorem exists_maximal_family (E : V → V → Prop) (s : Finset V) {length : ℕ}
    (hlen : 0 < length) :
    ∃ F : Finset (List V), PathFamily E s length F ∧
      PathBoundOn E (s \ F.biUnion List.toFinset) (length-1) := by
  classical
  induction s using strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ p : List V, DirectedPath E p ∧ p.length = length ∧ p.toFinset ⊆ s
    · obtain ⟨p, hp, hpLen, hpS⟩ := h
      let rem := s \ p.toFinset
      have hsub : rem ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro he
        have hne : p ≠ [] := by
          intro hn
          rw [hn, List.length_nil] at hpLen
          omega
        let x := p.head hne
        have hx : x ∈ p.toFinset := List.mem_toFinset.mpr (List.head_mem _)
        have hxr : x ∈ rem := he.symm ▸ hpS hx
        exact (mem_sdiff.mp hxr).2 hx
      obtain ⟨F, hF, hcap⟩ := ih rem hsub
      have between (q : List V) (hq : q ∈ F) : Disjoint p.toFinset q.toFinset := by
        rw [disjoint_left]
        intro x hx hq'
        exact (mem_sdiff.mp ((hF.valid q hq).2.2 hq')).2 hx
      refine ⟨insert p F, ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨hp, hpLen, hpS⟩
        · obtain ⟨hQ, hlenQ, hsubQ⟩ := hF.valid q hq
          exact ⟨hQ, hlenQ, hsubQ.trans sdiff_subset⟩
      · intro q hq r hr hne
        have hq' : q ∈ insert p F := hq
        have hr' : r ∈ insert p F := hr
        rcases mem_insert.mp hq' with hqEq | hqF
        · subst q
          rcases mem_insert.mp hr' with hrEq | hrF
          · exact (hne hrEq.symm).elim
          · exact between _ hrF
        · rcases mem_insert.mp hr' with hrEq | hrF
          · subst r
            exact (between _ hqF).symm
          · exact hF.disjoint hqF hrF hne
      · apply hcap.mono
        intro v hv
        rw [mem_sdiff, biUnion_insert, mem_union] at hv
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv.1, fun h => hv.2 (Or.inl h)⟩,
          fun h => hv.2 (Or.inr h)⟩
    · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
      intro p hp hin
      by_contra! hlen'
      have he : length ≤ p.length := by omega
      have hS : (p.take length).toFinset ⊆ s := by
        intro v hv
        have hs := hin v ((List.take_sublist _ _).subset (List.mem_toFinset.mp hv))
        simpa using hs
      exact h ⟨p.take length, ⟨hp.1.sublist (List.take_sublist _ _), hp.2.take _⟩,
        by simp [List.length_take, Nat.min_eq_left he], hS⟩

end DirectedPath

namespace ColoredTournament

open DirectedPath PathClock

variable {V : Type*} [DecidableEq V] (T : ColoredTournament V)

private theorem family_bound {s : Finset V} {length : ℕ} (n : Fin 3 → ℕ) (i : Fin 3)
    (hb : ∀ j, PathBoundOn (T.avoid j) s (n j))
    {F : Finset (List V)} (hF : PathFamily (T.avoid i) s length F) :
    F.card * length ≤ 30 * boxMaximum n + 47 * (F.card * (n i - length)) := by
  classical
  let point (p : Vertex F length) : V :=
    p.1.val[p.2.val]'(by rw [(hF.valid _ p.1.prop).2.1]; exact p.2.isLt)
  have mem (p : Vertex F length) : point p ∈ p.1.val := List.getElem_mem _
  have point_in_s (p : Vertex F length) : point p ∈ s :=
    (hF.valid _ p.1.prop).2.2 (List.mem_toFinset.mpr (mem p))
  have inj : Function.Injective point := by
    intro p q he
    have hr : p.1 = q.1 := by
      by_contra! hn
      have hd := hF.disjoint p.1.prop q.1.prop (fun e => hn (Subtype.ext e))
      exact (Finset.disjoint_left.mp hd) (List.mem_toFinset.mpr (mem p))
        (List.mem_toFinset.mpr (he.symm ▸ mem q))
    rcases p with ⟨p,j⟩
    rcases q with ⟨q,k⟩
    change p = q at hr
    subst q
    have hp := (hF.valid _ p.prop).1.1
    apply Prod.ext (by rfl)
    apply Fin.ext
    exact (List.Nodup.getElem_inj hp).mp he
  let G : ColoredTournament (Vertex F length) :=
    ⟨fun u v => T.edge (point u) (point v), fun u v => T.color (point u) (point v),
      fun u v h => T.total _ _ (inj.ne h), fun u v => T.asymm _ _⟩
  have cap (j : Fin 3) : PathBound (G.avoid j) (n j) := by
    intro p hp
    have h := hb j (p.map point)
      ⟨hp.1.map inj, (List.isChain_map _).mpr hp.2⟩
      (fun a ha => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact point_in_s v)
    simpa using h
  have steps : Steps (G.avoid i) := by
    intro r j hj
    have path := (hF.valid _ r.prop).1.2
    have hi : j+1 < r.val.length := by rw [(hF.valid _ r.prop).2.1]; exact hj
    exact List.isChain_iff_getElem.mp path j hi
  simpa only [Fintype.card_coe] using pack_uniform_paths G n cap i steps

/-- Decrease one cap by deleting a maximal disjoint family of paths at its
chosen cutoff. The total deficit of these paths controls the deletion cost. -/
theorem prune_near_cap (s : Finset V) (n : Fin 3 → ℕ) (i : Fin 3) {length : ℕ}
    (hlen : 0 < length) (hnear : 94 * (n i - length) ≤ length)
    (hb : ∀ j, PathBoundOn (T.avoid j) s (n j)) :
    ∃ t ⊆ s, PathBoundOn (T.avoid i) t (length-1) ∧
      s.card ≤ t.card + 60 * boxMaximum n := by
  classical
  obtain ⟨F, hF, hc⟩ := exists_maximal_family (T.avoid i) s hlen
  let removed := F.biUnion List.toFinset
  have hsub : removed ⊆ s := by
    intro v hv
    obtain ⟨p, hpf, hvp⟩ := mem_biUnion.mp hv
    exact (hF.valid p hpf).2.2 hvp
  have hremoved : removed.card ≤ F.card * length := by
    calc
      _ ≤ ∑ p ∈ F, p.toFinset.card := card_biUnion_le
      _ = ∑ _p ∈ F, length := by
        apply sum_congr rfl
        intro p hp
        rw [List.toFinset_card_of_nodup (hF.valid p hp).1.1, (hF.valid p hp).2.1]
      _ = _ := by simp
  have htotal := card_sdiff_add_card_eq_card hsub
  have hcost := T.family_bound n i hb hF
  have hsmall := Nat.mul_le_mul_left F.card hnear
  rw [Nat.mul_left_comm] at hsmall
  refine ⟨s \ removed, sdiff_subset, hc, ?_⟩
  omega

end ColoredTournament
end Green88
