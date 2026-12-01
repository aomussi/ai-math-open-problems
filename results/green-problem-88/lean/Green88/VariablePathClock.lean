module

public import Green88.PathClock
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace Green88.VariablePathClock

/-- Positions on a family of vertex-disjoint paths, with one length per row. -/
abbrev Vertex (R : Type*) (length : R → ℕ) := Sigma fun r => Fin (length r)

variable {R : Type*} {length : R → ℕ}

theorem vertex_ext {u v : Vertex R length}
    (h : u.1 = v.1) (hi : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨r, i⟩
  rcases v with ⟨s, j⟩
  change r = s at h
  subst s
  exact congrArg (Sigma.mk r) (Fin.ext hi)

theorem row_cast {v : Vertex R length} {r : R} (h : v.1 = r) :
    (⟨r, Fin.cast (congrArg length h) v.2⟩ : Vertex R length) = v :=
  vertex_ext h.symm rfl

/-- The row edges are present in the directed graph. -/
def Steps (E : Vertex R length → Vertex R length → Prop) : Prop :=
  ∀ (r : R) (j : ℕ) (hj : j + 1 < length r),
    E ⟨r, ⟨j, by omega⟩⟩ ⟨r, ⟨j + 1, hj⟩⟩

def row (r : R) : List (Vertex R length) := List.ofFn fun j : Fin (length r) => ⟨r, j⟩

def segment (r : R) (a b : ℕ) : List (Vertex R length) := ((row r).take b).drop a

theorem segment_length {r : R} {a b : ℕ} (hb : b ≤ length r) :
    (segment (length := length) r a b).length = b - a := by
  simp [segment, row, Nat.min_eq_left hb]

theorem mem_segment {v : Vertex R length} {r : R} {a b : ℕ} :
    v ∈ segment r a b ↔ v.1 = r ∧ a ≤ v.2.val ∧ v.2.val < b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    have hsum : a + i < min b (length r) := by
      have hi' : i < min b (length r) - a := by simpa [segment, row] using hi
      omega
    have hv : (⟨r, ⟨a + i, hsum.trans_le (Nat.min_le_right _ _)⟩⟩ : Vertex R length) = v := by
      simpa [segment, row] using e
    have hr := congrArg Sigma.fst hv
    have hval := congrArg (fun u : Vertex R length => u.2.val) hv
    change a + i = v.2.val at hval
    have hbound := hsum.trans_le (Nat.min_le_left b (length r))
    exact ⟨hr.symm, by omega, by omega⟩
  · rcases v with ⟨r', j⟩
    rintro ⟨hr, haj, hjb⟩
    change r' = r at hr
    subst r'
    change a ≤ j.val at haj
    change j.val < b at hjb
    have hm : j.val < min b (length r) := lt_min hjb j.isLt
    have hi : j.val - a < (segment (length := length) r a b).length := by
      simp [segment, row]
      omega
    refine ⟨j.val - a, hi, ?_⟩
    simp [segment, row, show a + (j.val - a) = j.val by omega]

theorem segment_head {r : R} {a b : ℕ} (hab : a < b) (hb : b ≤ length r) :
    (segment (length := length) r a b).head? =
      some (⟨r, ⟨a, hab.trans_le hb⟩⟩ : Vertex R length) := by
  have hp : 0 < (segment (length := length) r a b).length := by
    rw [segment_length hb]
    omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
  simp [segment, row]

theorem segment_last {r : R} {a b : ℕ} (hab : a < b) (hb : b ≤ length r) :
    (segment (length := length) r a b).getLast? =
      some (⟨r, ⟨b - 1, by omega⟩⟩ : Vertex R length) := by
  have hlen := segment_length (r := r) (a := a) hb
  have hp : (segment (length := length) r a b).length - 1 <
      (segment (length := length) r a b).length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hp]
  simp [segment, row, Nat.min_eq_left hb,
    show a + (b - a - 1) = b - 1 by omega]

theorem segment_empty {r : R} {a b : ℕ} (hab : b ≤ a) :
    segment (length := length) r a b = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp [segment, row]
  omega

variable {E : Vertex R length → Vertex R length → Prop}

theorem row_path (steps : Steps E) (r : R) : DirectedPath E (row r) := by
  constructor
  · apply List.nodup_ofFn_ofInjective
    exact fun _ _ h => Fin.ext (congrArg (fun u : Vertex R length => u.2.val) h)
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp only [row, List.getElem_ofFn]
    exact steps r j (by simpa [row] using hj)

theorem segment_path (steps : Steps E) (r : R) (a b : ℕ) : DirectedPath E (segment r a b) :=
  ⟨(row_path steps r).1.sublist
      ((List.drop_sublist _ _).trans (List.take_sublist _ _)),
    ((row_path steps r).2.take b).drop a⟩

/-- A placement count specifies which initial portion of each row is visible. -/
def visible (count : R → ℕ) (v : Vertex R length) : Prop := v.2.val < count v.1

def Witness (E : Vertex R length → Vertex R length → Prop)
    (count : R → ℕ) (r : R) (p : List (Vertex R length)) : Prop :=
  DirectedPath E p ∧ (∀ v ∈ p, visible count v) ∧
    p.getLast? = (segment r 0 (count r)).getLast?

theorem Witness.advance {count next : R → ℕ} {r : R} {p : List (Vertex R length)}
    (hp : Witness E count r p) (steps : Steps E)
    (hmono : ∀ s, count s ≤ next s) (hn : next r ≤ length r) :
    Witness E next r (p ++ segment r (count r) (next r)) := by
  have hd : p.Disjoint (segment r (count r) (next r)) := by
    apply List.disjoint_left.mpr
    intro v hpv hseg
    have hv := hp.2.1 v hpv
    obtain ⟨hr, hl, _⟩ := mem_segment.mp hseg
    simp [visible, hr] at hv
    omega
  by_cases heq : count r = next r
  · rw [segment_empty (length := length) (r := r) (by omega), List.append_nil]
    exact ⟨hp.1, fun v hv => (hp.2.1 v hv).trans_le (hmono v.1), by rw [← heq]; exact hp.2.2⟩
  have hlt : count r < next r := lt_of_le_of_ne (hmono r) heq
  have hpnext : next r > 0 := by omega
  have bridge : ∀ u ∈ p.getLast?, ∀ v ∈ (segment r (count r) (next r)).head?, E u v := by
    intro u hu v hv
    rw [hp.2.2] at hu
    by_cases hz : count r = 0
    · simp [hz, segment, row] at hu
    have hm : 0 < count r := by omega
    rw [segment_last hm (hlt.le.trans hn), Option.mem_some_iff] at hu
    rw [segment_head hlt hn, Option.mem_some_iff] at hv
    subst u
    subst v
    have hi : count r - 1 + 1 = count r := by omega
    convert steps r (count r - 1) (by omega) using 1
    exact vertex_ext rfl hi.symm
  refine ⟨DirectedPath.append_of_disjoint hp.1 (segment_path steps _ _ _) hd bridge, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (hp.2.1 v hv).trans_le (hmono v.1)
    · obtain ⟨hr, _, hpos⟩ := mem_segment.mp hv
      simpa [visible, hr] using hpos
  · have hne : segment (length := length) r (count r) (next r) ≠ [] := by
      intro he
      have hl := segment_length (r := r) (a := count r) hn
      rw [he, List.length_nil] at hl
      omega
    rw [List.getLast?_append_of_ne_nil _ hne, segment_last hlt hn, segment_last hpnext hn]

/-- Longest visible witness for the current frontier of a row. -/
noncomputable def frontier (E : Vertex R length → Vertex R length → Prop)
    (k : ℕ) (count : R → ℕ) (r : R) : ℕ := by
  classical
  exact Nat.findGreatest (fun z => ∃ p, Witness E count r p ∧ p.length = z) k

theorem le_frontier {k : ℕ} (cap : PathBound E k) {count : R → ℕ} {r : R}
    {p : List (Vertex R length)} (hp : Witness E count r p) :
    p.length ≤ frontier E k count r := by
  classical
  exact Nat.le_findGreatest (cap _ hp.1) ⟨p, hp, rfl⟩

theorem frontier_attained {k : ℕ} (cap : PathBound E k) (steps : Steps E)
    (count : R → ℕ) (r : R) :
    ∃ p, Witness E count r p ∧ p.length = frontier E k count r := by
  classical
  have hp := segment_path steps r 0 (count r)
  have hw : Witness E count r (segment r 0 (count r)) := by
    refine ⟨hp, ?_, rfl⟩
    intro v hv
    have h := mem_segment.mp hv
    simpa [visible, h.1] using h.2.2
  have hex : ∃ p, Witness E count r p ∧ p.length = (segment (length := length) r 0 (count r)).length :=
    ⟨_, hw, rfl⟩
  unfold frontier
  exact Nat.findGreatest_spec (P := fun z => ∃ p, Witness E count r p ∧ p.length = z)
    (cap _ hp) hex

theorem frontier_cap {k : ℕ} (count : R → ℕ) (r : R) : frontier E k count r ≤ k := by
  classical
  exact Nat.findGreatest_le _

/-- Place the next vertex on an unfinished row once its longest visible
witness is no longer than the preceding time. -/
noncomputable def placed (E : Vertex R length → Vertex R length → Prop) (k : ℕ) :
    ℕ → R → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun r =>
    if placed E k t r < length r ∧ frontier E k (placed E k t) r ≤ t then
      placed E k t r + 1
    else placed E k t r

theorem placed_step (k t : ℕ) (r : R) :
    placed E k (t+1) r = placed E k t r ∨ placed E k (t+1) r = placed E k t r + 1 := by
  simp only [placed]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem placed_mono (k : ℕ) (r : R) : Monotone (fun t => placed E k t r) :=
  monotone_nat_of_le_succ fun t => by rcases placed_step (E := E) k t r with h | h <;> omega

theorem placed_bound (k t : ℕ) (r : R) : placed E k t r ≤ length r := by
  induction t with
  | zero => simp [placed]
  | succ t ih =>
    simp only [placed]
    split
    · rename_i ht
      exact ht.1
    · exact ih

private theorem frontier_grow {k : ℕ} (cap : PathBound E k) (steps : Steps E)
    {old next : R → ℕ} {r : R} (hm : ∀ s, old s ≤ next s) (hn : next r ≤ length r) :
    frontier E k old r + (next r - old r) ≤ frontier E k next r := by
  obtain ⟨p, hp, he⟩ := frontier_attained cap steps old r
  have hs := le_frontier cap (hp.advance steps hm hn)
  simpa only [List.length_append, he, segment_length hn] using hs

/-- Data for the placement proof on a family of disjoint paths. -/
structure Schedule (E : Vertex R length → Vertex R length → Prop) (k : ℕ) : Prop where
  steps : Steps E
  cap : PathBound E k

namespace Schedule

variable {k : ℕ} (clock : Schedule E k)
include clock

theorem frontier_lower (t : ℕ) (r : R) (hu : placed E k t r < length r) :
    t ≤ frontier E k (placed E k t) r := by
  induction t with
  | zero => omega
  | succ t ih =>
    have grow := frontier_grow clock.cap clock.steps
      (old := placed E k t) (next := placed E k (t+1)) (r := r)
      (fun s => placed_mono (E := E) k s (Nat.le_succ t)) (placed_bound (E := E) k (t+1) r)
    have ht : placed E k t r < length r :=
      (placed_mono (E := E) k r (Nat.le_succ t)).trans_lt hu
    have prev := ih ht
    by_cases h : frontier E k (placed E k t) r ≤ t
    · have hchange : placed E k (t+1) r = placed E k t r + 1 := by simp [placed, ht, h]
      omega
    · omega

theorem full (r : R) : placed E k k r = length r := by
  have hle := placed_bound (E := E) k k r
  by_contra! h
  have hlt : placed E k k r < length r := by omega
  have hlo := clock.frontier_lower k r hlt
  have hg := frontier_grow clock.cap clock.steps
    (next := length) (r := r) (fun s => placed_bound (E := E) k k s) (le_refl _)
  have hhi := frontier_cap (E := E) (k := k) length r
  omega

theorem eventually_visible (v : Vertex R length) :
    ∃ t, visible (placed E k t) v :=
  ⟨k, by simp [visible, clock.full]⟩

/-- The first positive time at which a vertex is visible. -/
noncomputable def time (v : Vertex R length) : ℕ := by
  classical
  exact Nat.find (clock.eventually_visible v)

theorem time_le_iff {v : Vertex R length} {t : ℕ} :
    clock.time v ≤ t ↔ v.2.val < placed E k t v.1 := by
  classical
  constructor
  · intro h
    have hp : visible (placed E k (clock.time v)) v := Nat.find_spec (clock.eventually_visible v)
    exact hp.trans_le (placed_mono k v.1 h)
  · intro h
    exact Nat.find_min' (clock.eventually_visible v) (show visible (placed E k t) v from h)

theorem time_pos (v : Vertex R length) : 0 < clock.time v := by
  apply Nat.pos_of_ne_zero
  intro he
  have hv := clock.time_le_iff.mp (he.le)
  simp [placed] at hv

theorem time_cap (v : Vertex R length) : clock.time v ≤ k :=
  clock.time_le_iff.mpr (by simp [clock.full])

theorem placed_at (v : Vertex R length) :
    placed E k (clock.time v - 1) v.1 = v.2.val ∧
      placed E k (clock.time v) v.1 = v.2.val + 1 := by
  have ht := clock.time_pos v
  have hw : ¬ v.2.val < placed E k (clock.time v - 1) v.1 := by
    rw [← clock.time_le_iff]
    omega
  have hv := clock.time_le_iff.mp (le_refl (clock.time v))
  have hs := placed_step (E := E) k (clock.time v - 1) v.1
  rw [show clock.time v - 1 + 1 = clock.time v by omega] at hs
  omega

theorem time_strict {r : R} {i j : Fin (length r)} (h : i < j) :
    clock.time ⟨r,i⟩ < clock.time ⟨r,j⟩ := by
  by_contra! hle
  have hb := clock.time_le_iff.mp hle
  have he := (clock.placed_at ⟨r,i⟩).2
  change j.val < placed E k (clock.time ⟨r,i⟩) r at hb
  change placed E k (clock.time ⟨r,i⟩) r = i.val + 1 at he
  change i.val < j.val at h
  omega

theorem time_row_injective (r : R) : Function.Injective (fun j : Fin (length r) => clock.time ⟨r,j⟩) :=
  (show StrictMono (fun j : Fin (length r) => clock.time ⟨r,j⟩) from fun _ _ h => clock.time_strict h).injective

theorem eq_of_row_time {u v : Vertex R length} (h : u.1 = v.1)
    (ht : clock.time u = clock.time v) : u = v := by
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  change r = s at h
  subst s
  exact congrArg (Sigma.mk r) (clock.time_row_injective r ht)

/-- A witness at time q persists until at least its own length. -/
theorem wait_through {q : ℕ} {r : R} {p : List (Vertex R length)}
    (hp : Witness E (placed E k q) r p) (d : ℕ) (hd : q + d ≤ p.length) :
    placed E k (q+d) r = placed E k q r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hi := ih (by omega)
    have hb : Witness E (placed E k (q+d)) r p := by
      refine ⟨hp.1, fun v hv => (hp.2.1 v hv).trans_le ?_, ?_⟩
      · exact placed_mono k _ (by omega)
      · simpa only [hi] using hp.2.2
    have hf := le_frontier clock.cap hb
    have hn : ¬ frontier E k (placed E k (q+d)) r ≤ q+d := by omega
    change placed E k (q+d+1) r = placed E k q r
    simp only [placed, hn, and_false, ite_false, hi]

noncomputable def occupied (r : R) : Finset ℕ :=
  Finset.univ.image (fun j : Fin (length r) => clock.time ⟨r,j⟩)

theorem mem_occupied {r : R} {t : ℕ} :
    t ∈ clock.occupied r ↔ ∃ j : Fin (length r), clock.time ⟨r,j⟩ = t := by
  simp [occupied]

theorem occupied_subset (r : R) : clock.occupied r ⊆ Finset.Icc 1 k := by
  intro t ht
  obtain ⟨j, rfl⟩ := clock.mem_occupied.mp ht
  exact Finset.mem_Icc.mpr ⟨clock.time_pos _, clock.time_cap _⟩

theorem occupied_card (r : R) : (clock.occupied r).card = length r := by
  unfold occupied
  rw [Finset.card_image_of_injective _ (clock.time_row_injective r)]
  simp

noncomputable def waits (r : R) (a b : ℕ) : Finset ℕ := Finset.Icc a b \ clock.occupied r

theorem waits_card (r : R) : (clock.waits r 1 k).card = k - length r := by
  have h := Finset.card_sdiff_add_card_eq_card (clock.occupied_subset r)
  rw [clock.occupied_card, Nat.card_Icc] at h
  change (clock.waits r 1 k).card + length r = k + 1 - 1 at h
  omega

theorem mem_time_segment {r : R} {a b : ℕ} (ha : 0 < a) {v : Vertex R length} :
    v ∈ segment r (placed E k (a-1) r) (placed E k b r) ↔
      v.1 = r ∧ a ≤ clock.time v ∧ clock.time v ≤ b := by
  rw [mem_segment]
  constructor
  · rintro ⟨hr, hlo, hhi⟩
    have hn : ¬ clock.time v ≤ a - 1 := fun ht => by
      have ho := clock.time_le_iff.mp ht
      have he := congrArg (placed E k (a-1)) hr
      omega
    exact ⟨hr, by omega, clock.time_le_iff.mpr (hr.symm ▸ hhi)⟩
  · rintro ⟨hr, hlo, hhi⟩
    refine ⟨hr, ?_, hr ▸ clock.time_le_iff.mp hhi⟩
    by_contra! h
    have ht : clock.time v ≤ a - 1 := clock.time_le_iff.mpr (hr.symm ▸ h)
    omega

theorem slots_eq_segment (r : R) {a b : ℕ} (ha : 0 < a) :
    (Finset.Icc a b ∩ clock.occupied r).card =
      (segment (length := length) r (placed E k (a-1) r) (placed E k b r)).length := by
  classical
  let p := segment (length := length) r (placed E k (a-1) r) (placed E k b r)
  have himage : p.toFinset.image clock.time = Finset.Icc a b ∩ clock.occupied r := by
    ext t
    constructor
    · intro ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hr, hlo, hhi⟩ := (clock.mem_time_segment ha).mp (List.mem_toFinset.mp hv)
      refine Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, clock.mem_occupied.mpr
        ⟨Fin.cast (congrArg length hr) v.2, congrArg clock.time (row_cast hr)⟩⟩
    · intro ht
      obtain ⟨ht, ho⟩ := Finset.mem_inter.mp ht
      obtain ⟨j, rfl⟩ := clock.mem_occupied.mp ho
      exact Finset.mem_image.mpr ⟨⟨r,j⟩,
        List.mem_toFinset.mpr ((clock.mem_time_segment ha).mpr
          ⟨rfl, (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩), rfl⟩
  have hinj : Set.InjOn clock.time (p.toFinset : Set (Vertex R length)) := by
    intro x hx y hy he
    have hrx := ((clock.mem_time_segment ha).mp (List.mem_toFinset.mp hx)).1
    have hry := ((clock.mem_time_segment ha).mp (List.mem_toFinset.mp hy)).1
    have hc : Fin.cast (congrArg length hrx) x.2 = Fin.cast (congrArg length hry) y.2 :=
      clock.time_row_injective r (by simpa only [row_cast hrx, row_cast hry] using he)
    exact (row_cast hrx).symm.trans ((congrArg (Sigma.mk r) hc).trans (row_cast hry))
  rw [← himage, Finset.card_image_of_injOn hinj,
    List.toFinset_card_of_nodup (segment_path clock.steps _ _ _).1]

theorem segment_wait_count (r : R) {a b : ℕ} (ha : 0 < a) :
    (clock.waits r a b).card +
      (segment (length := length) r (placed E k (a-1) r) (placed E k b r)).length =
        b + 1 - a := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left (s₁ := Finset.Icc a b) (s₂ := clock.occupied r))
  have he : Finset.Icc a b \ (Finset.Icc a b ∩ clock.occupied r) = clock.waits r a b := by
    ext t
    simp [waits]
  rwa [he, clock.slots_eq_segment r ha, Nat.card_Icc] at h

theorem waits_after {q a y : ℕ} {r : R} {p : List (Vertex R length)}
    (ha : 0 < a) (haq : a ≤ q) (hp : Witness E (placed E k q) r p) (hy : q+y ≤ p.length) :
    (clock.waits r a (q+y)).card = (clock.waits r a q).card + y := by
  have he := clock.wait_through hp y hy
  have h0 := clock.segment_wait_count r (b := q) ha
  have h1 := clock.segment_wait_count r (b := q+y) ha
  rw [he] at h1
  omega

end Schedule
end Green88.VariablePathClock
