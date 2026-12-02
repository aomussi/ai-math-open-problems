module

public import Green88.IntervalStretch

@[expose] public section

namespace Green88
namespace DirectedPath

open Relation

variable {V : Type*} [DecidableEq V] {E : V → V → Prop}

omit [DecidableEq V] in
/-- Construct a source strong component and choose a root maximizing the given
priority on that component. A smallest predecessor set is a source component. -/
private theorem source_component {s : Finset V} (hs : s.Nonempty) (priority : V → ℕ) :
    ∃ (c : Finset V) (r : V), c ⊆ s ∧ r ∈ c ∧
      (∀ v ∈ c, priority v ≤ priority r) ∧
      (∀ v ∈ s, v ∉ c → ∀ y ∈ c, ¬ E v y) ∧
      ∀ v ∈ c, ReflTransGen (fun a b => a ∈ c ∧ b ∈ c ∧ E a b) r v := by
  classical
  let R : V → V → Prop := fun u v => u ∈ s ∧ v ∈ s ∧ E u v
  let predecessors (v : V) := s.filter fun u => ReflTransGen R u v
  obtain ⟨seed, hseed, hmin⟩ :=
    Finset.exists_min_image s (fun v => (predecessors v).card) hs
  let c := predecessors seed
  have hcs : c ⊆ s := Finset.filter_subset _ _
  have in_preds {v w : V} : v ∈ predecessors w ↔ v ∈ s ∧ ReflTransGen R v w :=
    Finset.mem_filter
  have equal_preds {v : V} (hv : v ∈ c) : predecessors v = c := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hws, hreach⟩ := in_preds.mp hw
      exact in_preds.mpr ⟨hws, hreach.trans (in_preds.mp hv).2⟩
    · exact hmin v (hcs hv)
  have hc : c.Nonempty := ⟨seed, in_preds.mpr ⟨hseed, .refl⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image c priority hc
  have closed {v y : V} (hv : v ∈ s) (hy : y ∈ c) (he : E v y) : v ∈ c :=
    in_preds.mpr ⟨hv, (in_preds.mp hy).2.head ⟨hv, hcs hy, he⟩⟩
  have stays_inside {v w : V} (path : ReflTransGen R v w) (hw : w ∈ c) :
      ReflTransGen (fun a b => a ∈ c ∧ b ∈ c ∧ E a b) v w := by
    induction path with
    | refl => exact .refl
    | @tail u x _ hux ih =>
      have hu := closed hux.1 hw hux.2.2
      exact (ih hu).tail ⟨hu, hw, hux.2.2⟩
  refine ⟨c, r, hcs, hr, hmax, fun v hv hn y hy he => hn (closed hv hy he), ?_⟩
  intro v hv
  have hp : r ∈ predecessors v := by rw [equal_preds hv]; exact hr
  exact stays_inside (in_preds.mp hp).2 hv

/-- An entry path supplies a lower bound on the left endpoint, measured in
zero-based coordinates. It meets the unprocessed set only at its last vertex. -/
private def EntryPaths (E : V → V → Prop) (ground s : Finset V) (a : V → ℕ) : Prop :=
  ∀ v ∈ s, ∃ u l, PathIn E ground u v l ∧ (∀ x ∈ l, x ∈ s → x = v) ∧ a v + 1 ≤ l.length

private theorem assemble_intervals {ground : Finset V} {L : ℕ} (hL : PathBound E L) :
    ∀ (s : Finset V), s ⊆ ground → ∀ a : V → ℕ, EntryPaths E ground s a →
      ∃ (w : Finset V) (I : IntervalAssignment E w L), w ⊆ s ∧ s.card ≤ 4 * w.card ∧
        ∀ v ∈ w, a v ≤ I.start v := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hsg a entry
    by_cases hs : s.Nonempty
    · obtain ⟨c, r, hcs, hr, hmax, source, reaches⟩ := source_component (E := E) hs a
      obtain ⟨batch, b, hkeep, hbc, hb, hcount, hclosed, through⟩ :=
        rooted_dense_suffix hr reaches
      have hbs := hbc.trans hcs
      have hbGround := hbs.trans hsg
      have hkeepC := hkeep.trans hbc
      have hkeepS := hkeep.trans hbs
      let rest := s \ batch
      have hrest : rest ⊆ s := Finset.sdiff_subset
      have hrestBatch : Disjoint batch rest := Finset.disjoint_sdiff
      have hdis : Disjoint b rest := hrestBatch.mono_left hkeep
      have hbudget : rest.card + batch.card = s.card := Finset.card_sdiff_add_card_eq_card hbs
      have hsmaller : rest ⊂ s := by
        have hpos := Finset.card_pos.mpr (hb.mono hkeep)
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨hrest, fun he => by have := congrArg Finset.card he; omega⟩
      have closed : ∀ v ∈ rest, ∀ y ∈ b, ¬ E v y := by
        intro v hv y hy
        by_cases hvc : v ∈ c
        · exact hclosed v hvc (Finset.mem_sdiff.mp hv).2 y hy
        · exact source v (hrest hv) hvc y (hkeepC hy)
      let stop := a r + b.card
      have toExit : ∀ y ∈ b, ∃ u l, PathIn E ground u y l ∧
          (∀ x ∈ l, x ∉ rest) ∧ stop ≤ l.length := by
        intro y hy
        obtain ⟨u, p, hp, hin, hpLen⟩ := entry r (hcs hr)
        obtain ⟨q, hq, hqLen⟩ := through y hy
        have hjoin : p.Disjoint q.tail := by
          apply List.disjoint_left.mpr
          intro x hx hxt
          obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hq.first
          have hxt' : x ∈ tl := hxt
          have hxr := hin x hx (hbs (hq.inside x (List.mem_cons_of_mem _ hxt')))
          exact (List.nodup_cons.mp hq.path.1).1 (hxr ▸ hxt')
        have hrBatch : r ∈ batch := hq.inside _ hq.first_mem
        refine ⟨u, p ++ q.tail, hp.append (hq.mono hbGround) hjoin, ?_, ?_⟩
        · intro x hx hxr
          rcases List.mem_append.mp hx with hp' | hq'
          · have he := hin x hp' (hrest hxr)
            exact Finset.disjoint_left.mp hrestBatch hrBatch (he ▸ hxr)
          · exact Finset.disjoint_left.mp hrestBatch (hq.inside _ (List.mem_of_mem_tail hq')) hxr
        · simp only [List.length_append, List.length_tail]
          have hqPos := List.length_pos_of_mem hq.first_mem
          dsimp [stop]
          omega
      have stop_le : stop ≤ L := by
        obtain ⟨y, hy⟩ := hb
        obtain ⟨_, l, hp, _, hlen⟩ := toExit y hy
        exact hlen.trans (hL l hp.path)
      have extend : ∀ v ∈ rest, (∃ y ∈ b, E y v) →
          ∃ u l, PathIn E ground u v l ∧ (∀ x ∈ l, x ∈ rest → x = v) ∧
            stop + 1 ≤ l.length := by
        intro v hv he
        obtain ⟨y, hy, hyv⟩ := he
        obtain ⟨u, l, hp, hout, hlen⟩ := toExit y hy
        have hne : y ≠ v := fun eq => Finset.disjoint_left.mp hdis hy (eq ▸ hv)
        have step : PathIn E ground y v [y,v] := by
          refine ⟨⟨by simp [hne], by simpa using hyv⟩, rfl, rfl, ?_⟩
          intro x hx
          rcases (show x = y ∨ x = v by simpa using hx) with rfl | rfl
          · exact hsg (hkeepS hy)
          · exact hsg (hrest hv)
        have separate : l.Disjoint [y,v].tail := by
          apply List.disjoint_left.mpr
          intro x hx hxv
          have eq : x = v := by simpa using hxv
          exact hout x hx (eq ▸ hv)
        refine ⟨u, l ++ [y,v].tail, hp.append step separate, ?_, ?_⟩
        · intro x hx hxRest
          rcases List.mem_append.mp hx with hxl | hxv
          · exact (hout x hxl hxRest).elim
          · simpa using hxv
        · simpa using Nat.succ_le_succ hlen
      let enters (v : V) := ∃ y ∈ b, E y v
      let a' (v : V) := if enters v then max (a v) stop else a v
      have monotone (v : V) : a v ≤ a' v := by
        dsimp [a']
        split <;> simp
      have entry' : EntryPaths E ground rest a' := by
        intro v hv
        by_cases hnext : enters v ∧ a v ≤ stop
        · obtain ⟨u, l, hp, hout, hlen⟩ := extend v hv hnext.1
          exact ⟨u, l, hp, hout, by simpa [a', hnext.1, max_eq_right hnext.2] using hlen⟩
        · have eq : a' v = a v := by
            by_cases he : enters v
            · have hle : stop ≤ a v := le_of_not_ge (fun h => hnext ⟨he, h⟩)
              simp [a', he, max_eq_left hle]
            · simp [a', he]
          obtain ⟨u, l, hp, hout, hlen⟩ := entry v (hrest hv)
          exact ⟨u, l, hp, fun x hx hxr => hout x hx (hrest hxr), eq ▸ hlen⟩
      obtain ⟨w, J, hwr, hwCount, hlower⟩ := ih rest hsmaller (hrest.trans hsg) a' entry'
      let I : IntervalAssignment E b L :=
        { block := fun _ => 0
          start := fun _ => a r
          stop := fun _ => stop
          proper := fun _ _ => ⟨by simpa [stop] using Finset.card_pos.mpr hb, stop_le⟩
          same := fun _ _ _ _ _ => ⟨rfl, rfl⟩
          room := fun _ _ => by simp [stop]
          forward := fun _ _ _ _ _ hn => (hn rfl).elim }
      have cross : ∀ y ∈ b, ∀ v ∈ w, E y v → I.stop y ≤ J.start v := by
        intro y hy v hv he
        have hnext : enters v := ⟨y, hy, he⟩
        exact (show stop ≤ a' v by simp [a', hnext]).trans (hlower v hv)
      have hdw : Disjoint b w := hdis.mono_right hwr
      let K := I.join J hdw (fun v hv => closed v (hwr hv)) cross
      refine ⟨b ∪ w, K, Finset.union_subset hkeepS (hwr.trans hrest), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdw]
        omega
      · intro v hv
        change a v ≤ if v ∈ b then a r else J.start v
        rcases Finset.mem_union.mp hv with hvb | hvw
        · simpa [hvb] using hmax v (hkeepC hvb)
        · have hn : v ∉ b := fun h => Finset.disjoint_left.mp hdw h hvw
          simpa [hn] using (monotone v).trans (hlower v hvw)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨∅, ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩,
        by simp, by simp, by simp⟩

/-- If every simple directed path has at most \`L\` vertices, at least one
quarter of any finite vertex set admits an interval assignment within \`L\`.
There is no orientation or color assumption on the edge relation. -/
theorem retain_unscaled_intervals (s : Finset V) {L : ℕ} (hL : PathBound E L) :
    ∃ (w : Finset V), w ⊆ s ∧ s.card ≤ 4 * w.card ∧ Nonempty (IntervalAssignment E w L) := by
  have begin : EntryPaths E s s (fun _ => 0) := by
    intro v hv
    exact ⟨v, [v], PathIn.single hv, by simp, by simp⟩
  obtain ⟨w, I, hws, hcard, _⟩ := assemble_intervals hL s (fun _ h => h) _ begin
  exact ⟨w, hws, hcard, ⟨I⟩⟩

end DirectedPath
end Green88
