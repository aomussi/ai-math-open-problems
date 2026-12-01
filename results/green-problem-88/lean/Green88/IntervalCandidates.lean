module

public import Green88.IntervalEmbedding
public import Green88.ExtremalFunctions

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath
open scoped BigOperators

private theorem keep_last_half {V : Type*} [DecidableEq V] (U : Finset V)
    (time : V → ℕ) (l : ℕ) (hinj : Set.InjOn time (U : Set V))
    (hmin : ∀ v ∈ U, l ≤ time v) :
    ∃ W ⊆ U, W.card = (U.card+1)/2 ∧
      ∀ v ∈ W, l + (U.card+1)/2 ≤ time v + 1 := by
  classical
  let h := (U.card+1)/2
  let good := U.filter (fun v => l+h ≤ time v+1)
  let bad := U.filter (fun v => ¬ l+h ≤ time v+1)
  have hb := card_filter_add_card_filter_not (s := U) (p := fun v => l+h ≤ time v+1)
  change good.card + bad.card = U.card at hb
  have hbad : bad.card ≤ h-1 := by
    have hs : bad.image time ⊆ Ico l (l+h-1) := by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      have hm := mem_filter.mp hv
      exact mem_Ico.mpr ⟨hmin v hm.1, by omega⟩
    have hc := card_le_card hs
    rw [card_image_of_injOn (hinj.mono (show (bad : Set V) ⊆ U from filter_subset _ _)),
      Nat.card_Ico] at hc
    omega
  have hh : h ≤ good.card := by
    dsimp [h] at *
    omega
  obtain ⟨W,hW,hWc⟩ := exists_subset_card_eq hh
  exact ⟨W,hW.trans (filter_subset _ _),hWc,fun v hv => (mem_filter.mp (hW hv)).2⟩

/-- If interblock edges precede the lower endpoint of their receiving block,
keeping half of each block gives intervals that fit the retained vertices. -/
theorem count_interval_candidates {V β : Type*} [Fintype β] [DecidableEq V]
    (T : ColoredTournament V) (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i))
    (U : Finset V) (block : V → β) (time : V → ℕ) (l : β → ℕ)
    (hlo : ∀ v ∈ U, 1 ≤ l (block v) ∧ l (block v) ≤ time v)
    (hhi : ∀ v ∈ U, time v ≤ n 0)
    (hinj : ∀ u ∈ U, ∀ v ∈ U, block u = block v → time u = time v → u = v)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, T.avoid 0 u v → block u ≠ block v →
      time u < l (block v)) :
    U.card ≤ 2 * boxMaximum n := by
  classical
  let group (b : β) := U.filter (fun u => block u = b)
  let h (b : β) := ((group b).card+1)/2
  have hlocal (b : β) := keep_last_half (group b) time (l b)
    (fun u hu v hv he => by
      have hu' := mem_filter.mp hu
      have hv' := mem_filter.mp hv
      exact hinj u hu'.1 v hv'.1 (hu'.2.trans hv'.2.symm) he)
    (fun u hu => by
      have hu' := mem_filter.mp hu
      exact hu'.2 ▸ (hlo u hu'.1).2)
  choose sel hsel hcount hroom using hlocal
  let W := (univ : Finset β).biUnion sel
  have mem_sel {v : V} (hv : v ∈ W) : v ∈ sel (block v) := by
    obtain ⟨b,_,he⟩ := mem_biUnion.mp hv
    have ht := (mem_filter.mp (hsel b he)).2
    exact ht.symm ▸ he
  have hW {v : V} (hv : v ∈ W) : v ∈ U := (mem_filter.mp (hsel _ (mem_sel hv))).1
  have hs : ((univ : Finset β) : Set β).PairwiseDisjoint sel := by
    intro a _ b _ hne
    change Disjoint (sel a) (sel b)
    rw [disjoint_left]
    intro v ha hb
    exact hne ((mem_filter.mp (hsel a ha)).2.symm.trans (mem_filter.mp (hsel b hb)).2)
  let enum := Fintype.equivFin β
  let tag (v : V) := (enum (block v)).val
  have htags {u v : V} (he : tag u = tag v) : block u = block v :=
    enum.injective (Fin.ext he)
  let J : IntervalAssignment (T.avoid 0) W (n 0) :=
    { block := tag
      start := fun v => l (block v)-1
      stop := fun v => l (block v)-1+h (block v)
      proper := by
        intro v hv
        have hpos : 0 < h (block v) := by
          change 0 < ((group (block v)).card+1)/2
          rw [← hcount]
          exact card_pos.mpr ⟨v,mem_sel hv⟩
        have hl := (hlo v (hW hv)).1
        have hh := hroom (block v) v (mem_sel hv)
        have ht := hhi v (hW hv)
        change l (block v) + h (block v) ≤ time v+1 at hh
        omega
      same := by intro u hu v hv he; rw [htags he]; exact ⟨rfl,rfl⟩
      room := by
        intro v hv
        have hsub : W.filter (fun u => tag u = tag v) ⊆ sel (block v) := by
          intro u hu
          obtain ⟨hu,he⟩ := mem_filter.mp hu
          exact htags he ▸ mem_sel hu
        have h' := (card_le_card hsub).trans_eq (hcount (block v))
        simpa only [Nat.add_sub_cancel_left] using h'
      forward := by
        intro u hu v hv he hne
        have hf := hsep u (hW hu) v (hW hv) he (fun hh => hne (congrArg (fun b => (enum b).val) hh))
        have hh := hroom (block u) u (mem_sel hu)
        change l (block u) + h (block u) ≤ time u+1 at hh
        have hu' := (hlo u (hW hu)).1
        change l (block u)-1+h (block u) ≤ l (block v)-1
        omega }
  obtain ⟨S, hc, hr, hcard⟩ := J.comparable_rectangle T
    (T.induced_path_bound W 1 (hb 1)) (T.induced_path_bound W 2 (hb 2))
  have hn : ![n 0,n 1,n 2] = n := by funext i; fin_cases i <;> rfl
  rw [hn] at hr
  have hbound : W.card ≤ boxMaximum n := le_boxMaximum ⟨S,hc,hr,hcard⟩
  have hsum : U.card = ∑ b : β, (group b).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hselSum : W.card = ∑ b : β, (sel b).card := card_biUnion hs
  have hhalf : (∑ b : β, (group b).card) ≤ ∑ b : β, 2*(sel b).card := by
    apply sum_le_sum
    intro b hb
    rw [hcount]
    omega
  rw [← mul_sum, ← hselSum, ← hsum] at hhalf
  exact hhalf.trans (Nat.mul_le_mul_left _ hbound)

end Green88.ColoredTournament
