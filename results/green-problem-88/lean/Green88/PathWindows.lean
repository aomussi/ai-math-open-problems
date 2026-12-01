module

public import Green88.PathSplice
public import Green88.ExtremalFunctions

@[expose] public section

namespace Green88.PathClock.Schedule

open Finset
open scoped BigOperators

variable {R : Type*} {length k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop}
variable (clock : Schedule E k)

noncomputable def lower (v : Vertex R length) : ℕ := clock.time (leader E v)
noncomputable def upper (v : Vertex R length) : ℕ := clock.time (v.1, lastIndex E v)

private theorem time_le_of_index_le (r : R) {i j : Fin length} (h : i ≤ j) :
    clock.time (r,i) ≤ clock.time (r,j) :=
  (show StrictMono (fun x : Fin length => clock.time (r,x)) from fun _ _ h => clock.time_strict h).monotone h

theorem lower_pos (v : Vertex R length) : 0 < clock.lower v := clock.time_pos _
theorem upper_cap (v : Vertex R length) : clock.upper v ≤ k := clock.time_cap _

theorem in_span (v : Vertex R length) : clock.lower v ≤ clock.time v ∧ clock.time v ≤ clock.upper v := by
  rcases v with ⟨r,j⟩
  have hj := (mem_component E (v := (r,j))).mpr (SameComponent.refl (E := E) (r := r) j)
  exact ⟨clock.time_le_of_index_le r (firstIndex_le E hj),
    clock.time_le_of_index_le r (le_lastIndex E hj)⟩

theorem mem_span_iff (v u : Vertex R length) :
    leader E u = leader E v ↔
      u.1 = v.1 ∧ clock.time u ∈ Icc (clock.lower v) (clock.upper v) := by
  rcases v with ⟨r,i⟩
  rcases u with ⟨s,j⟩
  constructor
  · intro he
    have hr : s = r := congrArg Prod.fst he
    subst s
    have hcomp : j ∈ component E (r,i) :=
      (mem_component E).mpr ((leader_eq_iff E).mp he).symm
    exact ⟨rfl, mem_Icc.mpr ⟨clock.time_le_of_index_le r (firstIndex_le E hcomp),
      clock.time_le_of_index_le r (le_lastIndex E hcomp)⟩⟩
  · rintro ⟨he, ht⟩
    change s = r at he
    subst s
    have htime := mem_Icc.mp ht
    have hlo : firstIndex E (r,i) ≤ j := by
      by_contra! h
      exact (not_lt_of_ge htime.1) (clock.time_strict h)
    have hhi : j ≤ lastIndex E (r,i) := by
      by_contra! h
      exact (not_lt_of_ge htime.2) (clock.time_strict h)
    exact (leader_eq_iff E).mpr ((mem_component E).mp (component_of_between clock.steps hlo hhi)).symm

theorem disjoint_spans {u v : Vertex R length} (hr : u.1 = v.1)
    (hne : leader E u ≠ leader E v) :
    clock.upper u < clock.lower v ∨ clock.upper v < clock.lower u := by
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  change r = s at hr
  subst s
  rcases le_total i j with h | h
  · exact Or.inl (clock.time_strict (components_ordered clock.steps h hne))
  · exact Or.inr (clock.time_strict (components_ordered clock.steps h hne.symm))

theorem span_forward {u v : Vertex R length} (hr : u.1 = v.1) (he : E u v)
    (hne : leader E u ≠ leader E v) : clock.upper u < clock.lower v := by
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  change r = s at hr
  subst s
  exact clock.time_strict (components_ordered clock.steps (edge_lt_in_row clock.steps he hne).le hne)

/-- The cutoff defining a late entrance into a component. -/
noncomputable def middle (v : Vertex R length) : ℕ :=
  clock.lower v + (2 * (clock.upper v - clock.lower v) + 2) / 3

noncomputable def windowOffset (v : Vertex R length) : ℕ := (clock.upper v - clock.lower v) / 6

def IsEntrance (v x : Vertex R length) : Prop :=
  x.1 ≠ v.1 ∧ clock.BackwardGood x.1 (clock.time x) ∧ clock.middle v ≤ clock.time x ∧
    ∃ e, leader E e = leader E v ∧ E x e

def HasEntrance (v : Vertex R length) : Prop := ∃ x, clock.IsEntrance v x

noncomputable def entrance (v : Vertex R length) : Vertex R length := by
  classical
  exact if h : clock.HasEntrance v then h.choose else v

theorem entrance_spec {v : Vertex R length} (h : clock.HasEntrance v) :
    clock.IsEntrance v (clock.entrance v) := by
  classical
  simpa [entrance, h] using h.choose_spec

structure ComponentWindow where
  slots : Finset ℕ
  start : ℕ
  stop : ℕ

/-- Sampling uses one end of a time span, and the assigned grid interval
uses the adjacent slots inside the same span. Grid coordinates are zero-based. -/
noncomputable def window (v : Vertex R length) : ComponentWindow := by
  classical
  let a := clock.lower v
  let b := clock.upper v
  let h := clock.windowOffset v
  exact if clock.HasEntrance v then
    ⟨Icc a (a+h), a+h-1, a+2*h⟩
  else ⟨Icc (b-h) b, b-2*h-1, b-h⟩

theorem window_bounds (v : Vertex R length) :
    (clock.window v).slots ⊆ Icc (clock.lower v) (clock.upper v) ∧
    (clock.window v).slots.card = clock.windowOffset v + 1 ∧
    clock.lower v ≤ (clock.window v).start + 1 ∧
    (clock.window v).start < (clock.window v).stop ∧
    (clock.window v).stop ≤ clock.upper v ∧
    (clock.window v).stop - (clock.window v).start = clock.windowOffset v + 1 := by
  classical
  have hp := clock.lower_pos v
  have hlo := (clock.in_span v).1.trans (clock.in_span v).2
  by_cases h : clock.HasEntrance v
  · simp only [window, h, ite_true, Nat.card_Icc]
    refine ⟨Icc_subset_Icc (le_refl _) (by unfold windowOffset; omega), ?_⟩
    unfold windowOffset
    omega
  · simp only [window, h, ite_false, Nat.card_Icc]
    refine ⟨Icc_subset_Icc (by unfold windowOffset; omega) (le_refl _), ?_⟩
    unfold windowOffset
    omega

theorem late_slots {v : Vertex R length} {t : ℕ} (h : ¬ clock.HasEntrance v)
    (ht : t ∈ (clock.window v).slots) :
    (clock.window v).stop ≤ t ∧ clock.middle v ≤ (clock.window v).start + 1 := by
  classical
  have hp := clock.lower_pos v
  have hl := (clock.in_span v).1.trans (clock.in_span v).2
  simp only [window, h, ite_false, mem_Icc] at ht ⊢
  unfold middle windowOffset at *
  omega

theorem early_slots {v : Vertex R length} {t : ℕ} (h : clock.HasEntrance v)
    (ht : t ∈ (clock.window v).slots) :
    t ≤ (clock.window v).start+1 := by
  classical
  have hp := clock.lower_pos v
  simp only [window, h, ite_true, mem_Icc] at ht ⊢
  omega

theorem early_stop {v : Vertex R length} (h : clock.HasEntrance v) :
    2 * (clock.window v).stop ≤ clock.lower v + clock.middle v := by
  classical
  simp only [window, h, ite_true]
  unfold windowOffset middle
  omega

theorem same_row_window_forward {u v : Vertex R length}
    (hrow : u.1 = v.1) (he : E u v) (hne : leader E u ≠ leader E v) :
    (clock.window (leader E u)).stop ≤ (clock.window (leader E v)).start := by
  have hr : (leader E u).1 = (leader E v).1 := hrow
  have hu := (clock.window_bounds (leader E u)).2.2.2.2.1
  have hv := (clock.window_bounds (leader E v)).2.2.1
  have h := clock.span_forward hrow he hne
  have hl (w : Vertex R length) : clock.lower (leader E w) = clock.lower w := by
    simp only [lower, leader_idem]
  have hh (w : Vertex R length) : clock.upper (leader E w) = clock.upper w := by
    rcases w with ⟨r,i⟩
    unfold upper
    change clock.time (r,lastIndex E (r, firstIndex E (r,i))) = _
    rw [lastIndex_eq_of_leader_eq E (leader_idem E (r,i))]
  rw [hl] at hv
  rw [hh] at hu
  omega

theorem early_edge_forward {u v : Vertex R length} {bits : R → Bool}
    (hu : clock.HasEntrance (leader E u)) (hv : clock.HasEntrance (leader E v))
    (hvslot : clock.time v ∈ (clock.window (leader E v)).slots)
    (hgood : clock.ForwardGood v.1 (clock.time v))
    (hrow : u.1 ≠ v.1)
    (hvbit : bits v.1 = false) (hxbit : bits (clock.entrance (leader E u)).1 = true)
    (he : E u v) :
    (clock.window (leader E u)).stop ≤ (clock.window (leader E v)).start := by
  let B := leader E u
  let x := clock.entrance B
  have ⟨hxr, hxg, hxp, z, hzB, hxz⟩ := clock.entrance_spec hu
  have hxvr : x.1 ≠ v.1 := by
    intro h
    change bits x.1 = true at hxbit
    rw [h, hvbit] at hxbit
    contradiction
  have huB : leader E u = leader E B := (leader_idem E u).symm
  have ⟨hzu, hztime⟩ := (clock.mem_span_iff B z).mp hzB
  have ⟨hurow, hutime⟩ := (clock.mem_span_iff B u).mp huB
  have hcomponent {w : Vertex R length} (h : leader E w = leader E B) : w.2 ∈ component E B := by
    rcases B with ⟨r,i⟩
    rcases w with ⟨s,j⟩
    have hh : s = r := congrArg Prod.fst h
    subst s
    exact (mem_component E).mpr ((leader_eq_iff E).mp h).symm
  have hcompz := hcomponent hzB
  have hcompu := hcomponent huB
  obtain ⟨path, hpath, hfirst, hlast, hlocal⟩ :=
    path_inside_component E (r := B.1) (z := B.2) hcompz hcompu
  have hzEq : (B.1, z.2) = z := Prod.ext hzu.symm rfl
  have huEq : (B.1, u.2) = u := Prod.ext hurow.symm rfl
  rw [hzEq] at hfirst
  rw [huEq] at hlast
  have hspan (w : Vertex R length) (hw : w ∈ path) :
      w.1 = B.1 ∧ clock.lower B ≤ clock.time w ∧ clock.time w ≤ clock.upper B := by
    obtain ⟨hrow', hm⟩ := hlocal w hw
    have heq : w = (B.1,w.2) := Prod.ext hrow' rfl
    have hl : leader E w = leader E B := by
      rw [heq]
      exact (leader_eq_iff E).mpr ((mem_component E).mp hm).symm
    exact ⟨hrow', mem_Icc.mp ((clock.mem_span_iff B w).mp hl).2⟩
  change clock.middle B ≤ clock.time x at hxp
  have hd : clock.lower B ≤ clock.time x ∧
      2*(clock.upper B-clock.lower B) ≤ 3*(clock.time x-clock.lower B) := by
    unfold middle at hxp
    omega
  have H := clock.ordered_exit hpath hfirst hlast hspan hxr
    (show v.1 ≠ B.1 from hrow.symm) hxvr hxz he (clock.lower_pos B) (clock.upper_cap B)
    hd.1 hd.2 hxg hgood
  have hc := clock.early_slots hv hvslot
  have hw := clock.early_stop hu
  change 2*(clock.window B).stop ≤ clock.lower B + clock.middle B at hw
  change clock.lower B + clock.time x < 2 * clock.time v at H
  change (clock.window B).stop ≤ _
  omega

variable [Fintype R] [DecidableEq R]

theorem card_row_times (r : R) (slots : Finset ℕ) :
    (univ.filter (fun v : Vertex R length => v.1 = r ∧ clock.time v ∈ slots)).card =
      (slots ∩ clock.occupied r).card := by
  classical
  let vertices := univ.filter (fun v : Vertex R length => v.1 = r ∧ clock.time v ∈ slots)
  have hi : Set.InjOn clock.time (vertices : Set (Vertex R length)) := by
    intro u hu v hv he
    have hu' := (mem_filter.mp hu).2.1
    have hv' := (mem_filter.mp hv).2.1
    apply Prod.ext (hu'.trans hv'.symm)
    apply clock.time_row_injective r
    rw [show u = (r,u.2) from Prod.ext hu' rfl, show v = (r,v.2) from Prod.ext hv' rfl] at he
    exact he
  have he : vertices.image clock.time = slots ∩ clock.occupied r := by
    ext t
    constructor
    · intro ht
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      obtain ⟨hr, hslot⟩ := (mem_filter.mp hv).2
      refine mem_inter.mpr ⟨hslot, clock.mem_occupied.mpr ⟨v.2, ?_⟩⟩
      exact congrArg clock.time (Prod.ext hr.symm rfl)
    · intro ht
      have ⟨hslot, ho⟩ := mem_inter.mp ht
      obtain ⟨j, hj⟩ := clock.mem_occupied.mp ho
      exact mem_image.mpr ⟨(r,j), mem_filter.mpr ⟨mem_univ _, rfl, hj.symm ▸ hslot⟩, hj⟩
  rw [← he, card_image_of_injOn hi]

private theorem inter_card_add_sdiff (s t : Finset ℕ) :
    (s ∩ t).card + (s \ t).card = s.card := by
  have he : s \ (s ∩ t) = s \ t := by ext x; simp
  rw [Nat.add_comm, ← he]
  exact card_sdiff_add_card_eq_card inter_subset_left

noncomputable def rawCandidates : Finset (Vertex R length) := by
  classical
  exact univ.filter fun v => clock.time v ∈ (clock.window (leader E v)).slots

noncomputable def lateCandidates : Finset (Vertex R length) := by
  classical
  exact clock.rawCandidates.filter fun v => ¬ clock.HasEntrance (leader E v) ∧
    clock.BackwardGood v.1 (clock.time v)

noncomputable def earlyCandidates : Finset (Vertex R length) := by
  classical
  exact clock.rawCandidates.filter fun v => clock.HasEntrance (leader E v) ∧
    clock.ForwardGood v.1 (clock.time v)

omit [DecidableEq R] in
@[simp] theorem mem_rawCandidates {v : Vertex R length} :
    v ∈ clock.rawCandidates ↔ clock.time v ∈ (clock.window (leader E v)).slots := by
  classical
  simp [rawCandidates]

omit [DecidableEq R] in
@[simp] theorem mem_lateCandidates {v : Vertex R length} :
    v ∈ clock.lateCandidates ↔ clock.time v ∈ (clock.window (leader E v)).slots ∧
      ¬ clock.HasEntrance (leader E v) ∧ clock.BackwardGood v.1 (clock.time v) := by
  classical
  simp [lateCandidates]

omit [DecidableEq R] in
@[simp] theorem mem_earlyCandidates {v : Vertex R length} :
    v ∈ clock.earlyCandidates ↔ clock.time v ∈ (clock.window (leader E v)).slots ∧
      clock.HasEntrance (leader E v) ∧ clock.ForwardGood v.1 (clock.time v) := by
  classical
  simp [earlyCandidates]

private theorem raw_card_lower :
    Fintype.card (Vertex R length) ≤ 6 * clock.rawCandidates.card +
      5 * (Fintype.card R * (k-length)) := by
  classical
  let reps := (univ : Finset (Vertex R length)).image (leader E)
  let span (B : Vertex R length) := Icc (clock.lower B) (clock.upper B)
  let gap (B : Vertex R length) := clock.waits B.1 (clock.lower B) (clock.upper B)
  let valid (B : Vertex R length) := (clock.window B).slots
  have hrep (B : Vertex R length) : B ∈ reps → leader E B = B := by
    intro h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact leader_idem E _
  have im (v : Vertex R length) : leader E v ∈ reps := mem_image_of_mem _ (mem_univ _)
  have htot : Fintype.card (Vertex R length) =
      ∑ B ∈ reps, (span B ∩ clock.occupied B.1).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (fun v _ => im v)]
    apply sum_congr rfl
    intro B hB
    have he : univ.filter (fun v : Vertex R length => leader E v = B) =
        univ.filter (fun v : Vertex R length => v.1 = B.1 ∧ clock.time v ∈ span B) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, span, ← clock.mem_span_iff B v, hrep B hB]
    rw [he]
    exact clock.card_row_times B.1 (span B)
  have hraw : clock.rawCandidates.card = ∑ B ∈ reps, (valid B ∩ clock.occupied B.1).card := by
    rw [card_eq_sum_card_fiberwise (fun v _ => im v)]
    apply sum_congr rfl
    intro B hB
    have he : clock.rawCandidates.filter (fun v => leader E v = B) =
        univ.filter (fun v : Vertex R length => v.1 = B.1 ∧ clock.time v ∈ valid B) := by
      ext v
      simp only [mem_filter, mem_univ, clock.mem_rawCandidates, true_and]
      constructor
      · rintro ⟨hslot, hleader⟩
        rw [hleader] at hslot
        have hr := congrArg (fun u : Vertex R length => u.1) hleader
        exact ⟨hr, hslot⟩
      · rintro ⟨hrow, ht⟩
        have hb := (clock.mem_span_iff B v).mpr ⟨hrow, (clock.window_bounds B).1 ht⟩
        rw [hrep B hB] at hb
        exact ⟨hb.symm ▸ ht, hb⟩
    rw [he]
    exact clock.card_row_times B.1 (valid B)
  have hw : ∑ B ∈ reps, (gap B).card ≤ Fintype.card R * (k-length) := by
    let put (B : Vertex R length) := (gap B).image (Prod.mk B.1)
    let total (r : R) := (clock.waits r 1 k).image (Prod.mk r)
    have dh : (reps : Set (Vertex R length)).PairwiseDisjoint put := by
      intro B hB C hC hBC
      change Disjoint (put B) (put C)
      rw [disjoint_left]
      intro p hpB hpC
      obtain ⟨t, ht, he⟩ := mem_image.mp hpB
      obtain ⟨s, hs, e⟩ := mem_image.mp hpC
      have heq : (B.1,t) = (C.1,s) := he.trans e.symm
      have hr := congrArg (fun u : R × ℕ => u.1) heq
      have hts := congrArg (fun u : R × ℕ => u.2) heq
      change B.1 = C.1 at hr
      change t = s at hts
      have hn : leader E B ≠ leader E C := by simpa [hrep B hB, hrep C hC] using hBC
      have hB' := mem_Icc.mp (mem_sdiff.mp ht).1
      have hC' := mem_Icc.mp (mem_sdiff.mp hs).1
      rw [← hts] at hC'
      rcases clock.disjoint_spans hr hn with h | h
      · exact (not_lt_of_ge (hC'.1.trans hB'.2)) h
      · exact (not_lt_of_ge (hB'.1.trans hC'.2)) h
    have hsub : reps.biUnion put ⊆ (univ : Finset R).biUnion total := by
      intro p hp
      obtain ⟨B, _, hp'⟩ := mem_biUnion.mp hp
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hp'
      have ⟨hi, ho⟩ := mem_sdiff.mp ht
      have htime := mem_Icc.mp hi
      refine mem_biUnion.mpr ⟨B.1, mem_univ _, mem_image.mpr ⟨t, mem_sdiff.mpr ⟨?_, ho⟩, rfl⟩⟩
      exact mem_Icc.mpr ⟨(clock.lower_pos B).trans_le htime.1, htime.2.trans (clock.upper_cap B)⟩
    calc
      _ = ∑ B ∈ reps, (put B).card := by
        apply sum_congr rfl
        intro B _
        rw [show (put B).card = (gap B).card from
          card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      _ = (reps.biUnion put).card := (card_biUnion dh).symm
      _ ≤ ((univ : Finset R).biUnion total).card := card_le_card hsub
      _ ≤ ∑ r : R, (total r).card := card_biUnion_le
      _ = _ := by
        have hf (r : R) : (total r).card = k-length := by
          dsimp only [total]
          rw [card_image_of_injective _ (f := Prod.mk r) (fun _ _ h => congrArg Prod.snd h),
            clock.waits_card]
        simp [hf]
  have local_loss (B : Vertex R length) :
      (span B ∩ clock.occupied B.1).card ≤
        6 * (valid B ∩ clock.occupied B.1).card + 5 * (gap B).card := by
    have hfull := inter_card_add_sdiff (span B) (clock.occupied B.1)
    have hsel := inter_card_add_sdiff (valid B) (clock.occupied B.1)
    have hs := card_le_card (sdiff_subset_sdiff_left (clock.occupied B.1) (clock.window_bounds B).1)
    have ww : (valid B).card = clock.windowOffset B + 1 := (clock.window_bounds B).2.1
    change (valid B \ clock.occupied B.1).card ≤ (gap B).card at hs
    change (span B ∩ clock.occupied B.1).card + (gap B).card = (span B).card at hfull
    rw [ww] at hsel
    have hh : (span B).card ≤ 6 * (clock.windowOffset B + 1) := by
      simp only [span, Nat.card_Icc, windowOffset]
      have hi := (clock.in_span B).1.trans (clock.in_span B).2
      omega
    omega
  rw [htot, hraw]
  calc
    _ ≤ ∑ B ∈ reps, (6 * (valid B ∩ clock.occupied B.1).card + 5 * (gap B).card) :=
      sum_le_sum (fun B _ => local_loss B)
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; omega

private theorem bad_vertex_count (bad : R → Finset ℕ) (budget : ℕ)
    (h : ∀ r, (bad r).card ≤ budget * (k-length)) :
    (univ.filter (fun v : Vertex R length => clock.time v ∈ bad v.1)).card ≤
      budget * (Fintype.card R * (k-length)) := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := univ.filter (fun v : Vertex R length => clock.time v ∈ bad v.1))
    (t := (univ : Finset R)) (f := Prod.fst) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _r : R, budget * (k-length) := by
      apply sum_le_sum
      intro r _
      have he : (univ.filter (fun v : Vertex R length => clock.time v ∈ bad v.1)).filter
          (fun v => v.1 = r) = univ.filter (fun v : Vertex R length =>
            v.1 = r ∧ clock.time v ∈ bad r) := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨ht, rfl⟩
          exact ⟨rfl, ht⟩
        · rintro ⟨rfl, ht⟩
          exact ⟨ht, rfl⟩
      rw [he, clock.card_row_times]
      exact (card_le_card inter_subset_left).trans (h r)
    _ = _ := by simp [Nat.mul_left_comm]

/-- Each component contributes at least one sixth of its span before
charging the waits in its window and the two endpoint failures. -/
theorem candidates_lower :
    Fintype.card (Vertex R length) ≤
      6 * (clock.lateCandidates.card + clock.earlyCandidates.card) +
        47 * (Fintype.card R * (k-length)) := by
  classical
  let back := univ.filter (fun v : Vertex R length => clock.time v ∈ clock.badBackward v.1)
  let front := univ.filter (fun v : Vertex R length => clock.time v ∈ clock.badForward v.1)
  have hb := clock.bad_vertex_count clock.badBackward 3 clock.badBackward_card
  have hf := clock.bad_vertex_count clock.badForward 4 clock.badForward_card
  have hsub : clock.rawCandidates ⊆ clock.lateCandidates ∪ clock.earlyCandidates ∪ (back ∪ front) := by
    intro v hv
    have ht := clock.mem_rawCandidates.mp hv
    have ho : clock.time v ∈ clock.occupied v.1 := clock.mem_occupied.mpr ⟨v.2, by cases v; rfl⟩
    by_cases h : clock.HasEntrance (leader E v)
    · by_cases hg : clock.ForwardGood v.1 (clock.time v)
      · exact mem_union_left _ (mem_union_right _ (clock.mem_earlyCandidates.mpr ⟨ht,h,hg⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          clock.mem_badForward.mpr ⟨ho,hg⟩⟩))
    · by_cases hg : clock.BackwardGood v.1 (clock.time v)
      · exact mem_union_left _ (mem_union_left _ (clock.mem_lateCandidates.mpr ⟨ht,h,hg⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
          clock.mem_badBackward.mpr ⟨ho,hg⟩⟩))
  have hs := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hl := clock.raw_card_lower
  change back.card ≤ _ at hb
  change front.card ≤ _ at hf
  omega

end Green88.PathClock.Schedule
