module

public import Green88.MatchedSplice
public import Green88.MatchingDeficit
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Green88.VariablePathClock.Schedule

open Finset Green88.MatchedComparison
open scoped BigOperators

variable {R : Type*} {length : R → ℕ} {k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop} (clock : Schedule E k)

private theorem slot_partition (r : R) :
    ∃ P : SlotPartition (Icc 1 k), ∀ b ∈ P.blocks, ∀ x ∈ clock.occupied r,
      x ∈ Icc b.1 b.2 → ∃ j : Fin (length r), b = (clock.lower ⟨r,j⟩, clock.upper ⟨r,j⟩) := by
  classical
  let span (j : Fin (length r)) := (clock.lower ⟨r,j⟩, clock.upper ⟨r,j⟩)
  let real := univ.image span
  let unused := (Icc 1 k).filter (fun x => ¬ ∃ b ∈ real, x ∈ Icc b.1 b.2)
  let dummy := unused.image (fun t => (t,t))
  have hd (b : ℕ × ℕ) (hb : b ∈ dummy) :
      ∃ t ∈ Icc 1 k, b = (t,t) ∧ ∀ c ∈ real, t ∉ Icc c.1 c.2 := by
    obtain ⟨t,ht,he⟩ := mem_image.mp hb
    have hm := mem_filter.mp ht
    exact ⟨t,hm.1,he.symm,fun c hc hm' => hm.2 ⟨c,hc,hm'⟩⟩
  have hReal (b : ℕ × ℕ) (hb : b ∈ real) :
      b.1 ≤ b.2 ∧ Icc b.1 b.2 ⊆ Icc 1 k := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hm := clock.in_span ⟨r,j⟩
    exact ⟨hm.1.trans hm.2, Icc_subset_Icc (clock.lower_pos _) (clock.upper_cap _)⟩
  have hRD (b c : ℕ × ℕ) (hb : b ∈ real) (hc : c ∈ dummy) :
      b.2 < c.1 ∨ c.2 < b.1 := by
    obtain ⟨t,_,rfl,ht⟩ := hd c hc
    have he := ht b hb
    simp only [mem_Icc] at he
    omega
  refine ⟨⟨real ∪ dummy, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact hReal b hb
    · obtain ⟨t,ht,rfl,_⟩ := hd b hb
      exact ⟨le_rfl, by simpa using (singleton_subset_iff.mpr ht : {t} ⊆ Icc 1 k)⟩
  · intro x hx
    by_cases h : ∃ b ∈ real, x ∈ Icc b.1 b.2
    · obtain ⟨b,hb,hx⟩ := h
      exact ⟨b, mem_union_left _ hb, hx⟩
    · exact ⟨(x,x), mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)),
        mem_Icc.mpr ⟨le_rfl,le_rfl⟩⟩
  · intro b hb c hc hn
    rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp hc with hc | hc
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      have hn' : leader E ⟨r,i⟩ ≠ leader E ⟨r,j⟩ := by
        intro hh
        exact hn (Prod.ext (clock.span_same hh).1 (clock.span_same hh).2)
      exact clock.disjoint_spans rfl hn'
    · exact hRD b c hb hc
    · exact (hRD c b hc hb).symm
    · obtain ⟨a,_,rfl,_⟩ := hd b hb
      obtain ⟨d,_,rfl,_⟩ := hd c hc
      exact lt_or_gt_of_ne (fun e => hn (Prod.ext e e))
  · intro b hb x ho hx
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨j,_,he⟩ := mem_image.mp hb
      exact ⟨j,he.symm⟩
    · obtain ⟨t,_,rfl,ht⟩ := hd b hb
      have he : x = t := (mem_Icc.mp hx).1.antisymm' (mem_Icc.mp hx).2
      subst x
      obtain ⟨j,hj⟩ := clock.mem_occupied.mp ho
      exact (ht (span j) (mem_image_of_mem _ (mem_univ _))
        (hj ▸ mem_Icc.mpr (clock.in_span ⟨r,j⟩))).elim

/-- A matched pair uses a target and a source in the same row component. -/
structure MatchedPairs [Fintype R] (s : ℝ) where
  pairs : Finset (Vertex R length × Vertex R length)
  targets : Set.InjOn Prod.fst (pairs : Set (Vertex R length × Vertex R length))
  sources : Set.InjOn Prod.snd (pairs : Set (Vertex R length × Vertex R length))
  good : ∀ p ∈ pairs, clock.TargetGood s p.1 ∧ clock.SourceGood s p.2 ∧
    leader E p.1 = leader E p.2 ∧ clock.time p.1+
      offset s (clock.lower p.1, clock.upper p.1) ≤ clock.time p.2
  lower_bound : (1-separation s) *
    ((Fintype.card (Vertex R length) : ℝ) - deficitCoefficient s *
      (((∑ r : R, (k-length r)) : ℕ) : ℝ)) ≤ (pairs.card : ℝ)

set_option maxHeartbeats 1000000 in
theorem exists_matchedPairs [Fintype R] {s : ℝ} (hs : Admissible s) :
    Nonempty (clock.MatchedPairs s) := by
  classical
  choose parts hparts using clock.slot_partition
  have hlocal (r : R) := row_matching (parts r) hs (clock.occupied r) (clock.occupied_subset r)
  choose S htar hsrc hgood hlen using hlocal
  let P : Finset (Vertex R length × Vertex R length) := univ.filter (fun p =>
    p.1.1 = p.2.1 ∧ (clock.time p.1,clock.time p.2) ∈ S p.1.1)
  have hP {p : Vertex R length × Vertex R length} : p ∈ P ↔
      p.1.1 = p.2.1 ∧ (clock.time p.1,clock.time p.2) ∈ S p.1.1 := by
    simp [P]
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp q hq he
    have ep := hP.mp hp
    have eq := hP.mp hq
    have er : p.1.1 = q.1.1 := congrArg Sigma.fst he
    have eq' : (clock.time q.1,clock.time q.2) ∈ S p.1.1 := er.symm ▸ eq.2
    have ht := htar p.1.1 ep.2 eq' (congrArg clock.time he)
    exact Prod.ext he (clock.eq_of_row_time (ep.1.symm.trans (er.trans eq.1)) (congrArg Prod.snd ht))
  · intro p hp q hq he
    have ep := hP.mp hp
    have eq := hP.mp hq
    have er : p.1.1 = q.1.1 := ep.1.trans ((congrArg Sigma.fst he).trans eq.1.symm)
    have eq' : (clock.time q.1,clock.time q.2) ∈ S p.1.1 := er.symm ▸ eq.2
    have ht := hsrc p.1.1 ep.2 eq' (congrArg clock.time he)
    exact Prod.ext (clock.eq_of_row_time er (congrArg Prod.fst ht)) he
  · intro p hp
    obtain ⟨hr, hm⟩ := hP.mp hp
    obtain ⟨hf, hb, b, hbp, h₁, h₂, h₃⟩ := hgood _ _ hm
    obtain ⟨j,hj⟩ := hparts _ _ hbp _ (mem_forwardSlots.mp hf).1 h₁
    let v : Vertex R length := ⟨p.1.1,j⟩
    change b = (clock.lower v, clock.upper v) at hj
    have hl := congrArg Prod.fst hj
    have hu := congrArg Prod.snd hj
    change b.1 = clock.lower v at hl
    change b.2 = clock.upper v at hu
    have ha : leader E p.1 = leader E v := (clock.mem_span_iff _ _).mpr
      ⟨rfl, by rw [← hl, ← hu]; exact h₁⟩
    have hc : leader E p.2 = leader E v := (clock.mem_span_iff _ _).mpr
      ⟨hr.symm, by rw [← hl, ← hu]; exact h₂⟩
    have hSrc : clock.SourceGood s p.2 := by
      unfold SourceGood
      exact hr ▸ (mem_backwardSlots.mp hb).2
    refine ⟨(mem_forwardSlots.mp hf).2, hSrc, ha.trans hc.symm, ?_⟩
    rw [(clock.span_same ha).1, (clock.span_same ha).2, ← hj]
    exact h₃
  · have hp : P.card = ∑ r : R, (S r).card := by
      rw [card_eq_sum_card_fiberwise (f := fun p : Vertex R length × Vertex R length => p.1.1)
        (t := (univ : Finset R)) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro r _
      let group := P.filter (fun p => p.1.1 = r)
      let times (p : Vertex R length × Vertex R length) := (clock.time p.1,clock.time p.2)
      have he : group.image times = S r := by
        ext x
        constructor
        · intro hx
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
          have hm := mem_filter.mp hp
          exact hm.2 ▸ (hP.mp hm.1).2
        · intro hx
          obtain ⟨hl,hr,_⟩ := hgood r x hx
          obtain ⟨i,hi⟩ := clock.mem_occupied.mp (mem_forwardSlots.mp hl).1
          obtain ⟨j,hj⟩ := clock.mem_occupied.mp (mem_backwardSlots.mp hr).1
          have e : times (⟨r,i⟩,⟨r,j⟩) = x := Prod.ext hi hj
          have h' : times (⟨r,i⟩,⟨r,j⟩) ∈ S r := by rw [e]; exact hx
          exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hP.mpr ⟨rfl,h'⟩,rfl⟩,e⟩
      have hinj : Set.InjOn times (group : Set (Vertex R length × Vertex R length)) := by
        intro p hp q hq ht
        have ep := mem_filter.mp hp
        have eq := mem_filter.mp hq
        have er : p.1.1 = q.1.1 := ep.2.trans eq.2.symm
        have es : p.2.1 = q.2.1 := (hP.mp ep.1).1.symm.trans (er.trans (hP.mp eq.1).1)
        exact Prod.ext (clock.eq_of_row_time er (congrArg Prod.fst ht))
          (clock.eq_of_row_time es (congrArg Prod.snd ht))
      exact ((card_image_of_injOn hinj).symm.trans (congrArg Finset.card he))
    have hsum := sum_le_sum (s := (univ : Finset R)) (fun r _ => hlen r)
    have hwait (r : R) : (Icc 1 k \ clock.occupied r).card = k-length r :=
      clock.waits_card r
    simp only [clock.occupied_card,hwait] at hsum
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hsum
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, hp, Nat.cast_sum] using hsum

end Green88.VariablePathClock.Schedule
