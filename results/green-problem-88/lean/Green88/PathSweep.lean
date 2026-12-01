module

public import Green88.PathPruning

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath
open scoped BigOperators

abbrev RemovedPath (V : Type*) := Fin 3 × List V

def RemovedPath.vertices {V : Type*} [DecidableEq V] (p : RemovedPath V) : Finset V :=
  p.2.toFinset

def RemovedPath.level {V : Type*} (a b : ℕ) (p : RemovedPath V) : ℕ :=
  p.2.length * (if p.1 = 0 then a else b)

def sweepCaps (a b c j : ℕ) : Fin 3 → ℕ := ![j/a, j/b, c]

private theorem union_disjoint_paths {V : Type*} [DecidableEq V] {F G : Finset (RemovedPath V)}
    (hF : (F : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices)
    (hG : (G : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices)
    (hc : ∀ p ∈ G, Disjoint p.vertices (F.biUnion RemovedPath.vertices)) :
    ((F ∪ G : Finset (RemovedPath V)) : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices := by
  intro x hx y hy he
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hF hx hy he
  · exact (hc y hy).symm.mono_left (fun v hv => mem_biUnion.mpr ⟨x,hx,hv⟩)
  · exact (hc x hx).mono_right (fun v hv => mem_biUnion.mpr ⟨y,hy,hv⟩)
  · exact hG hx hy he

private theorem level_prune {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    {a b c j : ℕ} (ha : 0 < a) (hb : 0 < b) (S : Finset V) {i : Fin 3}
    (hi : i=0 ∨ i=1) (hcap : PathBoundOn (T.avoid i) S (sweepCaps a b c (j+1) i)) :
    ∃ F : Finset (RemovedPath V),
      (∀ p ∈ F, p.1=i ∧ DirectedPath (T.avoid i) p.2 ∧ p.vertices ⊆ S ∧ p.level a b=j+1)
      ∧ (F : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices
      ∧ PathBoundOn (T.avoid i) (S \ F.biUnion RemovedPath.vertices) (sweepCaps a b c j i) := by
  classical
  let d := if i=0 then a else b
  have hd : 0 < d := by dsimp [d]; split <;> assumption
  have hEq (j : ℕ) : sweepCaps a b c j i = j/d := by
    rcases hi with rfl | rfl <;> simp [d,sweepCaps]
  by_cases hdiv : d ∣ j+1
  · have hlen : 0 < (j+1)/d := by rw [Nat.succ_div_of_dvd hdiv]; exact Nat.succ_pos _
    obtain ⟨G,hG,hr⟩ := exists_maximal_family (T.avoid i) S hlen
    let F := G.image (fun p => (i,p))
    refine ⟨F, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨hp,hqLen,hS⟩ := hG.valid q hq
      refine ⟨rfl,hp,hS,?_⟩
      change q.length * d = j+1
      rw [hqLen]
      exact Nat.div_mul_cancel hdiv
    · intro p hp q hq he
      obtain ⟨u,hu,eu⟩ := mem_image.mp hp
      obtain ⟨v,hv,ev⟩ := mem_image.mp hq
      subst p
      subst q
      exact hG.disjoint hu hv (fun h => he (congrArg (Prod.mk i) h))
    · have hsame : F.biUnion RemovedPath.vertices = G.biUnion List.toFinset := by
        ext x
        constructor
        · intro hx
          obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hx
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact mem_biUnion.mpr ⟨q,hq,hm⟩
        · intro hx
          obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hp,hm⟩
      rw [hsame,hEq]
      simpa only [Nat.succ_div_of_dvd hdiv,Nat.add_sub_cancel_right] using hr
  · refine ⟨∅,by simp,by simp,?_⟩
    rw [hEq] at hcap
    simpa [hEq,Nat.succ_div_of_not_dvd hdiv] using hcap

/-- Histories of a two-color sweep. At each level the paths removed later
are contained in a subtournament with both caps at that level. -/
structure Sweep {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    (a b c j : ℕ) (S : Finset V) where
  paths : Finset (RemovedPath V)
  valid : ∀ p ∈ paths, (p.1=0 ∨ p.1=1) ∧
    DirectedPath (T.avoid p.1) p.2 ∧ p.vertices ⊆ S ∧ 0 < p.level a b ∧ p.level a b ≤ j
  disjoint : (paths : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices
  exhaust : paths.biUnion RemovedPath.vertices = S
  residual : ∀ t ≤ j, ∃ U ⊆ S, (∀ i, PathBoundOn (T.avoid i) U (sweepCaps a b c t i)) ∧
    ∀ p ∈ paths, p.level a b ≤ t → p.vertices ⊆ U

set_option maxHeartbeats 1000000 in
theorem sweep_exists {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) (S : Finset V)
    (hcap : ∀ i, PathBoundOn (T.avoid i) S (sweepCaps a b c j i)) :
    Nonempty (Sweep T a b c j S) := by
  classical
  induction j generalizing S with
  | zero =>
    have h := (show PathBoundOn (T.avoid 0) S 0 from by simpa [sweepCaps] using hcap 0).empty_of_zero
    subst S
    refine ⟨⟨∅,by simp,by simp,by simp,?_⟩⟩
    intro t ht
    have : t=0 := by omega
    subst t
    exact ⟨∅,Subset.rfl,hcap,by simp⟩
  | succ j ih =>
    obtain ⟨F₀,hF₀,hd₀,h₀⟩ := level_prune T ha hb S (Or.inl rfl) (hcap 0)
    let W₀ := F₀.biUnion RemovedPath.vertices
    let S₀ := S \ W₀
    obtain ⟨F₁,hF₁,hd₁,h₁⟩ := level_prune T ha hb S₀ (Or.inr rfl)
      ((hcap 1).mono sdiff_subset)
    let W₁ := F₁.biUnion RemovedPath.vertices
    let S₁ := S₀ \ W₁
    have hcap' (i : Fin 3) : PathBoundOn (T.avoid i) S₁ (sweepCaps a b c j i) := by
      fin_cases i
      · exact h₀.mono sdiff_subset
      · exact h₁
      · exact (hcap 2).mono (sdiff_subset.trans sdiff_subset)
    obtain ⟨rec⟩ := ih S₁ hcap'
    let F := F₀ ∪ F₁ ∪ rec.paths
    have hsOverall : S₁ ⊆ S := sdiff_subset.trans sdiff_subset
    have hW₀ : W₀ ⊆ S := by
      intro v hv
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hv
      exact (hF₀ p hp).2.2.1 hm
    have hW₁ : W₁ ⊆ S₀ := by
      intro v hv
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hv
      exact (hF₁ p hp).2.2.1 hm
    refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · rcases mem_union.mp hp with hp | hp
        · obtain ⟨hcol,hpath,hn,he⟩ := hF₀ p hp
          exact ⟨Or.inl hcol,hcol.symm ▸ hpath,hn,by omega,by omega⟩
        · obtain ⟨hcol,hpath,hn,he⟩ := hF₁ p hp
          exact ⟨Or.inr hcol,hcol.symm ▸ hpath,hn.trans sdiff_subset,by omega,by omega⟩
      · obtain ⟨hcol,hpath,hn,hpos,hlev⟩ := rec.valid p hp
        exact ⟨hcol,hpath,hn.trans hsOverall,hpos,hlev.trans (Nat.le_succ j)⟩
    · have h01 : ((↑(F₀ ∪ F₁)) : Set (RemovedPath V)).PairwiseDisjoint RemovedPath.vertices := by
        apply union_disjoint_paths hd₀ hd₁
        intro p hp
        rw [disjoint_left]
        intro v hv hw
        exact (mem_sdiff.mp ((hF₁ p hp).2.2.1 hv)).2 hw
      apply union_disjoint_paths h01 rec.disjoint
      intro p hp
      rw [disjoint_left]
      intro v hv hw
      have hvS₁ := (rec.valid p hp).2.2.1 hv
      obtain ⟨q,hq,hqv⟩ := mem_biUnion.mp hw
      rcases mem_union.mp hq with hq | hq
      · exact (mem_sdiff.mp (mem_sdiff.mp hvS₁).1).2 (mem_biUnion.mpr ⟨q,hq,hqv⟩)
      · exact (mem_sdiff.mp hvS₁).2 (mem_biUnion.mpr ⟨q,hq,hqv⟩)
    · rw [show F.biUnion RemovedPath.vertices =
          W₀ ∪ W₁ ∪ rec.paths.biUnion RemovedPath.vertices by
        ext v
        simp only [F,W₀,W₁,mem_biUnion,mem_union]
        constructor
        · rintro ⟨p,(hp | hp) | hp,h⟩
          · exact Or.inl (Or.inl ⟨p,hp,h⟩)
          · exact Or.inl (Or.inr ⟨p,hp,h⟩)
          · exact Or.inr ⟨p,hp,h⟩
        · rintro ((⟨p,hp,h⟩ | ⟨p,hp,h⟩) | ⟨p,hp,h⟩)
          · exact ⟨p,Or.inl (Or.inl hp),h⟩
          · exact ⟨p,Or.inl (Or.inr hp),h⟩
          · exact ⟨p,Or.inr hp,h⟩
      , rec.exhaust, union_assoc]
      rw [show W₁ ∪ S₁ = S₀ from Finset.union_sdiff_of_subset hW₁]
      exact Finset.union_sdiff_of_subset hW₀
    · intro t ht
      by_cases he : t = j+1
      · subst t
        refine ⟨S,Subset.rfl,hcap,?_⟩
        intro p hp _
        rcases mem_union.mp hp with hp | hp
        · exact (mem_union.mp hp).elim (fun h => (hF₀ p h).2.2.1)
            (fun h => (hF₁ p h).2.2.1.trans sdiff_subset)
        · exact (rec.valid p hp).2.2.1.trans hsOverall
      · obtain ⟨U,hu,hcapU,hpaths⟩ := rec.residual t (by omega)
        refine ⟨U,hu.trans hsOverall,hcapU,?_⟩
        intro p hp hpt
        rcases mem_union.mp hp with hp | hp
        · rcases mem_union.mp hp with hp | hp
          · have he := (hF₀ p hp).2.2.2
            omega
          · have he := (hF₁ p hp).2.2.2
            omega
        · exact hpaths p hp hpt

theorem Sweep.total_length {V : Type*} [DecidableEq V] {T : ColoredTournament V}
    {a b c j : ℕ} {S : Finset V} (I : Sweep T a b c j S) :
    ∑ p ∈ I.paths, p.2.length = S.card := by
  calc
    _ = (I.paths.biUnion RemovedPath.vertices).card := by
      rw [card_biUnion I.disjoint]
      exact sum_congr rfl fun p hp => (List.toFinset_card_of_nodup (I.valid p hp).2.1.1).symm
    _ = S.card := congrArg Finset.card I.exhaust

end Green88.ColoredTournament
