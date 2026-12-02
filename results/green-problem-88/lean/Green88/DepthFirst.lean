module

public import Green88.PathBudget
public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega
public import Aesop

@[expose] public section

namespace Green88
namespace DirectedPath

variable {V : Type*} [DecidableEq V]

/-- A depth-first search frontier, read from the newest active vertex back to its root. -/
private structure Frontier (E : V → V → Prop) (s done : Finset V)
    (stack : List V) (unseen : Finset V) : Prop where
  path : DirectedPath (flip E) stack
  cover : ∀ v, v ∈ s ↔ v ∈ done ∨ v ∈ stack ∨ v ∈ unseen
  done_stack : ∀ v ∈ done, v ∉ stack
  done_unseen : ∀ v ∈ done, v ∉ unseen
  stack_unseen : ∀ v ∈ stack, v ∉ unseen
  size : done.card + stack.length + unseen.card = s.card
  closed : ∀ a ∈ done, ∀ b ∈ unseen, ¬ E a b

private theorem Frontier.push {E : V → V → Prop} {s done unseen : Finset V} {stack : List V}
    (h : Frontier E s done stack unseen) {v : V} (hv : v ∈ unseen)
    (next : ∀ a ∈ stack.head?, E a v) :
    Frontier E s done (v :: stack) (unseen.erase v) := by
  have hvStack : v ∉ stack := fun hm => h.stack_unseen v hm hv
  have hvDone : v ∉ done := fun hm => h.done_unseen v hm hv
  refine ⟨⟨List.nodup_cons.mpr ⟨hvStack, h.path.1⟩, h.path.2.cons next⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h.cover x, List.mem_cons, Finset.mem_erase]
    by_cases hx : x = v
    · simp [hx, hv]
    · simp [hx]
  · intro x hx
    simp only [List.mem_cons, not_or]
    exact ⟨fun he => hvDone (he ▸ hx), h.done_stack x hx⟩
  · exact fun x hx hm => h.done_unseen x hx (Finset.mem_erase.mp hm).2
  · intro x hx hm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Finset.mem_erase.mp hm).1 rfl
    · exact h.stack_unseen x hx (Finset.mem_erase.mp hm).2
  · have hs := h.size
    have hp := Finset.card_pos.mpr ⟨v, hv⟩
    rw [List.length_cons, Finset.card_erase_of_mem hv]
    omega
  · exact fun a ha b hb => h.closed a ha b (Finset.mem_erase.mp hb).2

private theorem Frontier.pop {E : V → V → Prop} {s done unseen : Finset V} {v : V} {stack : List V}
    (h : Frontier E s done (v :: stack) unseen) (next : ∀ b ∈ unseen, ¬ E v b) :
    Frontier E s (insert v done) stack unseen := by
  have hv : v ∉ done := fun hm => h.done_stack v hm (List.mem_cons_self ..)
  refine ⟨⟨(List.nodup_cons.mp h.path.1).2, h.path.2.tail⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h.cover x, Finset.mem_insert, List.mem_cons]
    tauto
  · intro x hx hh
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (List.nodup_cons.mp h.path.1).1 hh
    · exact h.done_stack x hx (List.mem_cons_of_mem _ hh)
  · intro x hx hh
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.stack_unseen x (List.mem_cons_self ..) hh
    · exact h.done_unseen x hx hh
  · exact fun x hx => h.stack_unseen x (List.mem_cons_of_mem _ hx)
  · have hs := h.size
    rw [Finset.card_insert_of_notMem hv]
    simp only [List.length_cons] at hs
    omega
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact next b hb
    · exact h.closed a ha b hb

private theorem finish_cut {E : V → V → Prop} {s : Finset V} {k : ℕ} (hk : k ≤ s.card) :
    ∃ done stack unseen, Frontier E s done stack unseen ∧ done.card = k := by
  classical
  have advance : ∀ fuel (done : Finset V) (stack : List V) (unseen : Finset V),
      2 * unseen.card + stack.length = fuel → Frontier E s done stack unseen →
      done.card ≤ k →
      ∃ f p u, Frontier E s f p u ∧ f.card = k := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro done stack unseen hFuel state hDone
      by_cases hEq : done.card = k
      · exact ⟨done, stack, unseen, state, hEq⟩
      have push (v : V) (hv : v ∈ unseen) (next : ∀ a ∈ stack.head?, E a v) :
          ∃ f p u, Frontier E s f p u ∧ f.card = k := by
        apply ih (2 * (unseen.erase v).card + (v :: stack).length) _ done (v :: stack)
          (unseen.erase v) rfl (state.push hv next) hDone
        have hp := Finset.card_pos.mpr ⟨v, hv⟩
        rw [Finset.card_erase_of_mem hv, List.length_cons]
        omega
      cases stack with
      | nil =>
        obtain ⟨v, hv⟩ : unseen.Nonempty := by
          apply Finset.card_pos.mp
          have hs := state.size
          simp only [List.length_nil, Nat.add_zero] at hs
          omega
        exact push v hv (by simp)
      | cons v stack =>
        by_cases hNext : ∃ w ∈ unseen, E v w
        · obtain ⟨w, hw, he⟩ := hNext
          exact push w hw (by simpa)
        · have hclosed : ∀ w ∈ unseen, ¬ E v w := fun w hw he => hNext ⟨w, hw, he⟩
          refine ih (2 * unseen.card + stack.length) ?_ (insert v done) stack unseen
            rfl (state.pop hclosed) ?_
          · simp only [List.length_cons] at hFuel
            omega
          · have hv : v ∉ done := fun hm => state.done_stack v hm (List.mem_cons_self ..)
            rw [Finset.card_insert_of_notMem hv]
            omega
  exact advance _ ∅ [] s rfl
    ⟨by simp [DirectedPath], by simp, by simp, by simp, by simp, by simp, by simp⟩ (by simp)

omit [DecidableEq V] in
private theorem reverse_path {E : V → V → Prop} {l : List V}
    (h : DirectedPath (flip E) l) : DirectedPath E l.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr h.2⟩

/-- Keep an ordered partition into blocks of size at most k. Edges between the kept
blocks all point towards smaller block numbers. Each full block costs at most L
deleted vertices, where L bounds the number of vertices on a simple directed path. -/
theorem ordered_blocks {E : V → V → Prop} {L k : ℕ} (hL : PathBound E L) (hk : 0 < k)
    (s : Finset V) :
    ∃ (w : Finset V) (block : V → ℕ), w ⊆ s ∧
      (s.card - w.card) * k ≤ s.card * L ∧
      (∀ a : ℕ, (w.filter fun v => block v = a).card ≤ k) ∧
      ∀ a ∈ w, ∀ b ∈ w, E a b → block b ≤ block a := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ k
    · exact ⟨s, fun _ => 0, fun _ h => h, by simp,
        fun _ => (Finset.card_filter_le ..).trans hs, fun _ _ _ _ _ => le_rfl⟩
    obtain ⟨f, p, u, h, hf⟩ := finish_cut (E := E) (by omega : k ≤ s.card)
    have hfs : f ⊆ s := fun v hv => (h.cover v).mpr (Or.inl hv)
    have hus : u ⊆ s := fun v hv => (h.cover v).mpr (Or.inr (Or.inr hv))
    have hp : p.length ≤ L := by simpa using hL p.reverse (reverse_path h.path)
    have hsize := h.size
    have huCard : u.card < s.card := by omega
    have hproper : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨hus, fun he => huCard.ne (congrArg Finset.card he)⟩
    obtain ⟨v, b, hvu, hvbudget, hvblock, hvedge⟩ := ih u hproper
    have hdis : Disjoint f v := Finset.disjoint_left.mpr fun x hx hxv =>
      h.done_unseen x hx (hvu hxv)
    let label (x : V) := if x ∈ f then 0 else b x + 1
    have hcard : (f ∪ v).card = k + v.card := by rw [Finset.card_union_of_disjoint hdis, hf]
    have hvCard : v.card ≤ u.card := Finset.card_le_card hvu
    refine ⟨f ∪ v, label, Finset.union_subset hfs (hvu.trans hus), ?_, ?_, ?_⟩
    · rw [hcard, show s.card - (k + v.card) = p.length + (u.card - v.card) by omega, Nat.add_mul]
      calc
        _ ≤ L * k + u.card * L := Nat.add_le_add (Nat.mul_le_mul_right k hp) hvbudget
        _ = (k + u.card) * L := by rw [Nat.add_mul, Nat.mul_comm L k]
        _ ≤ _ := Nat.mul_le_mul_right L (by omega)
    · intro a
      cases a with
      | zero =>
        have hsub : ((f ∪ v).filter fun x => label x = 0) ⊆ f := by
          intro x hx
          simpa [label] using (Finset.mem_filter.mp hx).2
        exact (Finset.card_le_card hsub).trans hf.le
      | succ a =>
        have hsub : ((f ∪ v).filter fun x => label x = a + 1) ⊆ v.filter (fun x => b x = a) := by
          intro x hx
          obtain ⟨hx, hl⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hx with hx | hx
          · simp [label, hx] at hl
          · have hn : x ∉ f := fun hxf => Finset.disjoint_left.mp hdis hxf hx
            exact Finset.mem_filter.mpr ⟨hx, by simpa [label, hn] using hl⟩
        exact (Finset.card_le_card hsub).trans (hvblock a)
    · intro x hx y hy he
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · simp [label, hx, hy]
      · exact (h.closed x hx y (hvu hy) he).elim
      · simp [label, hy]
      · have hn : x ∉ f := fun he => Finset.disjoint_left.mp hdis he hx
        have hm : y ∉ f := fun he => Finset.disjoint_left.mp hdis he hy
        simpa [label, hn, hm] using hvedge x hx y hy he

private theorem discovered_card {y u : Finset V} {v : V} (hv : v ∈ u) :
    (y \ u.erase v).card = (y \ u).card + if v ∈ y then 1 else 0 := by
  classical
  by_cases hy : v ∈ y
  · have eq : y \ u.erase v = insert v (y \ u) := by
      ext x
      by_cases hx : x = v
      · subst x; simp [hy]
      · simp [hx]
    rw [eq, Finset.card_insert_of_notMem (by simp [hv]), ite_eq_left hy]
  · have eq : y \ u.erase v = y \ u := by
      ext x
      by_cases hx : x = v
      · subst x; simp [hy]
      · simp [hx]
    simp [eq, hy]

private theorem rooted_search {E : V → V → Prop} {s y : Finset V} {r : V} (hr : r ∈ s)
    (hy : y ⊆ s) {k : ℕ} (hk : 0 < k) :
    ∃ f p u, Frontier E s f p u ∧
      (p = [] ∧ r ∈ f ∧ (y \ u).card < k ∨
        p.getLast? = some r ∧ (∃ v ∈ y, p.head? = some v) ∧ (y \ u).card = k) := by
  classical
  let Hit (f : Finset V) (p : List V) (u : Finset V) : Prop :=
    p = [] ∧ r ∈ f ∧ (y \ u).card < k ∨
      p.getLast? = some r ∧ (∃ v ∈ y, p.head? = some v) ∧ (y \ u).card = k
  let Root (f : Finset V) (p : List V) : Prop :=
    p.getLast? = some r ∨ p = [] ∧ r ∈ f
  have enter {f u : Finset V} {p : List V} {v : V} (hv : v ∈ u)
      (hbelow : (y \ u).card < k) (hroot : (v :: p).getLast? = some r) :
      Hit f (v :: p) (u.erase v) ∨ (y \ u.erase v).card < k := by
    have he := discovered_card (y := y) hv
    by_cases hvy : v ∈ y
    · rw [ite_eq_left hvy] at he
      by_cases hhit : (y \ u.erase v).card = k
      · exact Or.inl (Or.inr ⟨hroot, ⟨v, hvy, rfl⟩, hhit⟩)
      · exact Or.inr (by omega)
    · rw [ite_eq_right hvy, Nat.add_zero] at he
      exact Or.inr (he ▸ hbelow)
  have advance : ∀ fuel (f : Finset V) (p : List V) (u : Finset V),
      2 * u.card + p.length = fuel → Frontier E s f p u →
      Root f p → (y \ u).card < k →
      ∃ done stack unseen, Frontier E s done stack unseen ∧ Hit done stack unseen := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro f p u hf state root below
      cases p with
      | nil =>
        exact ⟨f, [], u, state,
          Or.inl ⟨rfl, (root.resolve_left (by simp)).2, below⟩⟩
      | cons v p =>
        have hroot : (v :: p).getLast? = some r :=
          root.resolve_right (fun h => List.cons_ne_nil _ _ h.1)
        by_cases next : ∃ w ∈ u, E v w
        · obtain ⟨w, hw, he⟩ := next
          have hnew := state.push hw (by simpa using he)
          have hlast : (w :: v :: p).getLast? = some r := by simpa using hroot
          rcases enter hw below hlast with hhit | hless
          · exact ⟨f, w :: v :: p, u.erase w, hnew, hhit⟩
          · refine ih (2 * (u.erase w).card + (w :: v :: p).length) ?_
              f (w :: v :: p) (u.erase w) rfl hnew (Or.inl hlast) hless
            have hp := Finset.card_pos.mpr ⟨w, hw⟩
            rw [Finset.card_erase_of_mem hw, List.length_cons]
            omega
        · have hclosed : ∀ w ∈ u, ¬ E v w := fun w hw he => next ⟨w, hw, he⟩
          have hroot' : Root (insert v f) p := by
            cases p with
            | nil =>
              have eq : v = r := by simpa using hroot
              exact Or.inr ⟨rfl, by simp [eq]⟩
            | cons w p => exact Or.inl (by simpa using hroot)
          refine ih (2 * u.card + p.length) ?_ (insert v f) p u rfl
            (state.pop hclosed) hroot' below
          simp only [List.length_cons] at hf
          omega
  have initial : Frontier E s ∅ [] s :=
    ⟨by simp [DirectedPath], by simp, by simp, by simp, by simp, by simp, by simp⟩
  have first := initial.push hr (by simp)
  have below : (y \ s).card < k := by
    simpa [Finset.sdiff_eq_empty_iff_subset.mpr hy] using hk
  rcases enter hr below (show [r].getLast? = some r by rfl) with hhit | hless
  · exact ⟨∅, [r], s.erase r, first, hhit⟩
  · exact advance _ ∅ [r] (s.erase r) rfl first (Or.inl rfl) hless

/-- A search from `r` either finishes before reaching `k` vertices of `y`, giving a
nontrivial ordered cut, or hits the threshold with a path from `r` to a vertex of
`y` on the active stack. In the latter case the cardinal bounds count the
discovered target vertices and the undiscovered ones. -/
theorem rooted_cut {E : V → V → Prop} {s y : Finset V} {r : V} (hr : r ∈ s) (hy : y ⊆ s)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ y.card) :
    ∃ (f u : Finset V) (p : List V), f ⊆ s ∧ u ⊆ s ∧ Disjoint f u ∧
      (∀ a ∈ f, ∀ b ∈ u, ¬ E a b) ∧ f.card + u.card + p.length = s.card ∧
      (p = [] ∧ 0 < f.card ∧ 0 < u.card ∨
        DirectedPath E p ∧ p.head? = some r ∧ (∀ v ∈ p, v ∈ s) ∧
        (∃ v ∈ y, p.getLast? = some v) ∧
        k ≤ f.card + p.length ∧ y.card - k ≤ u.card) := by
  classical
  obtain ⟨f, p, u, state, hit⟩ := rooted_search hr hy hk (E := E)
  refine ⟨f, u, p.reverse,
    fun v hv => (state.cover v).mpr (Or.inl hv),
    fun v hv => (state.cover v).mpr (Or.inr (Or.inr hv)),
    Finset.disjoint_left.mpr state.done_unseen, state.closed, ?_, ?_⟩
  · simpa [List.length_reverse, Nat.add_right_comm] using state.size
  · have targetSizes := Finset.card_sdiff_add_card_inter y u
    have cap : (y ∩ u).card ≤ u.card := Finset.card_le_card Finset.inter_subset_right
    rcases hit with ⟨rfl, hrf, hlow⟩ | ⟨hfirst, ⟨v, hv, hlast⟩, hcount⟩
    · exact Or.inl ⟨rfl, Finset.card_pos.mpr ⟨r, hrf⟩, by omega⟩
    · have count : k ≤ f.card + p.length := by
        have sub : y \ u ⊆ f ∪ p.toFinset := by
          intro w hw
          obtain ⟨hwy, hwu⟩ := Finset.mem_sdiff.mp hw
          rcases (state.cover w).mp (hy hwy) with hf | hp | hu
          · exact Finset.mem_union_left _ hf
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hp)
          · exact (hwu hu).elim
        rw [← hcount]
        exact (Finset.card_le_card sub).trans
          (by simpa [List.toFinset_card_of_nodup state.path.1] using
            Finset.card_union_le f p.toFinset)
      exact Or.inr ⟨reverse_path state.path, by simpa using hfirst,
        fun w hw => (state.cover w).mpr (Or.inr (Or.inl (List.mem_reverse.mp hw))),
        ⟨v, hv, by simpa using hlast⟩, by simpa using count, by omega⟩

/-- If the remaining vertices are visited in decreasing order of their remaining
rank, keep the witnesses for the ranks at least `h`. -/
private def DeepVertices (E : V → V → Prop) (r : V) (scope unseen : Finset V) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ unseen.card →
    ∃ b : Finset V, b ⊆ unseen ∧ b.card = unseen.card + 1 - h ∧
      ∀ y ∈ b, ∃ l, PathIn E scope r y l ∧ h ≤ l.length

omit [DecidableEq V] in
private theorem DeepVertices.mono {E : V → V → Prop} {r : V}
    {scope scope' unseen : Finset V} (h : DeepVertices E r scope unseen)
    (hs : scope ⊆ scope') : DeepVertices E r scope' unseen := by
  intro k hk hk'
  obtain ⟨b, hb, hc, hp⟩ := h k hk hk'
  refine ⟨b, hb, hc, fun v hv => ?_⟩
  obtain ⟨l, hl, hlen⟩ := hp v hv
  exact ⟨l, hl.mono hs, hlen⟩

private theorem DeepVertices.add_discovery {E : V → V → Prop} {r v : V}
    {scope unseen : Finset V} {l : List V} (hv : v ∈ unseen)
    (hp : PathIn E scope r v l) (hsize : unseen.card ≤ l.length)
    (rest : DeepVertices E r scope (unseen.erase v)) : DeepVertices E r scope unseen := by
  have hCard := Finset.card_erase_of_mem hv
  intro h hh hcap
  by_cases hr : h ≤ (unseen.erase v).card
  · obtain ⟨b, hb, hc, hpaths⟩ := rest h hh hr
    have hn : v ∉ b := fun hm => (Finset.mem_erase.mp (hb hm)).1 rfl
    refine ⟨insert v b, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · exact (Finset.mem_erase.mp (hb hw)).2
    · rw [Finset.card_insert_of_notMem hn]
      omega
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨l, hp, hcap.trans hsize⟩
      · exact hpaths w hw
  · refine ⟨{v}, by simpa using hv, ?_, ?_⟩
    · rw [Finset.card_singleton]
      omega
    · intro w hw
      obtain rfl := Finset.mem_singleton.mp hw
      exact ⟨l, hp, hcap.trans hsize⟩

/-- From a prescribed root that reaches the entire search region, cut off an
unseen suffix and the active stack. Keep at least a quarter of the cut, with
rooted simple paths through the cut of length at least the number kept. -/
theorem rooted_dense_suffix {E : V → V → Prop} {s : Finset V} {r : V}
    (hr : r ∈ s)
    (reachable : ∀ v ∈ s, Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ E a b) r v) :
    ∃ batch b : Finset V, b ⊆ batch ∧ batch ⊆ s ∧ b.Nonempty ∧
      batch.card ≤ 4 * b.card ∧
      (∀ v ∈ s, v ∉ batch → ∀ y ∈ b, ¬ E v y) ∧
      ∀ y ∈ b, ∃ l, PathIn E batch r y l ∧ b.card ≤ l.length := by
  classical
  let Cut : Prop := ∃ batch b : Finset V, b ⊆ batch ∧ batch ⊆ s ∧ b.Nonempty ∧
      batch.card ≤ 4 * b.card ∧
      (∀ v ∈ s, v ∉ batch → ∀ y ∈ b, ¬ E v y) ∧
      ∀ y ∈ b, ∃ l, PathIn E batch r y l ∧ b.card ≤ l.length
  -- When the later search has no cut, its pushes supply witnesses back to
  -- the current frontier. A small stack then allows us to cut here.
  let Passed (p : List V) (u : Finset V) : Prop :=
    (0 < u.card → u.card < p.length) ∧ DeepVertices E r (p.toFinset ∪ u) u
  have decideHere {f u : Finset V} {p : List V} (state : Frontier E s f p u)
      (deep : DeepVertices E r (p.toFinset ∪ u) u) : Cut ∨ Passed p u := by
    by_cases h : 0 < u.card ∧ p.length ≤ u.card
    · left
      let k := u.card / 2 + 1
      have hk : 0 < k := by omega
      have hku : k ≤ u.card := by have := h.1; omega
      obtain ⟨b, hb, hc, hp⟩ := deep k hk hku
      let batch := p.toFinset ∪ u
      have hdis : Disjoint p.toFinset u :=
        Finset.disjoint_left.mpr fun w hw => state.stack_unseen w (List.mem_toFinset.mp hw)
      have hbatch : batch.card = p.length + u.card := by
        simp [batch, Finset.card_union_of_disjoint hdis, List.toFinset_card_of_nodup state.path.1]
      refine ⟨batch, b, hb.trans Finset.subset_union_right, ?_, Finset.card_pos.mp (by omega), ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact (state.cover w).mpr (Or.inr (Or.inl (List.mem_toFinset.mp hw)))
        · exact (state.cover w).mpr (Or.inr (Or.inr hw))
      · have := h.2
        dsimp [k] at hc
        omega
      · intro v hv hn y hy
        have hf : v ∈ f := by
          rcases (state.cover v).mp hv with hf | hpv | huv
          · exact hf
          · exact (hn (Finset.mem_union_left _ (List.mem_toFinset.mpr hpv))).elim
          · exact (hn (Finset.mem_union_right _ huv)).elim
        exact state.closed v hf y (hb hy)
      · intro y hy
        obtain ⟨l, hl, hlen⟩ := hp y hy
        exact ⟨l, hl, le_trans (by dsimp [k] at hc ⊢; omega) hlen⟩
    · exact Or.inr ⟨fun hu => lt_of_not_ge (fun hp => h ⟨hu, hp⟩), deep⟩
  have afterPush {f u : Finset V} {p : List V} {v : V}
      (state : Frontier E s f p u) (hv : v ∈ u)
      (next : ∀ a ∈ p.head?, E a v) (root : (v :: p).getLast? = some r)
      (rest : Passed (v :: p) (u.erase v)) : Cut ∨ Passed p u := by
    have hCard := Finset.card_erase_of_mem hv
    have hpos := Finset.card_pos.mpr ⟨v, hv⟩
    have hlen : u.card ≤ (v :: p).reverse.length := by
      rw [List.length_reverse, List.length_cons]
      by_cases hu : 0 < (u.erase v).card
      · have hb := rest.1 hu
        simp only [List.length_cons] at hb
        omega
      · omega
    have together : (v :: p).toFinset ∪ u.erase v ⊆ p.toFinset ∪ u := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with rfl | hw
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hw)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mp hw).2
    have hpath : PathIn E (p.toFinset ∪ u) r v (v :: p).reverse := by
      refine ⟨reverse_path (state.push hv next).path, ?_, by simp, ?_⟩
      · rw [List.head?_reverse]
        exact root
      intro w hw
      exact together (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_reverse.mp hw)))
    exact decideHere state ((rest.2.mono together).add_discovery hv hpath hlen)
  have exhausted {f u : Finset V} (state : Frontier E s f [] u) (hroot : r ∈ f) : u = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hf {w : V} (hw : Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ E a b) r w) :
        w ∈ f := by
      induction hw with
      | refl => exact hroot
      | @tail a b _ hab ha =>
        rcases (state.cover b).mp hab.2.1 with hb | hb | hb
        · exact hb
        · simp at hb
        · exact (state.closed a ha b hb hab.2.2).elim
    exact state.done_unseen v (hf (reachable v ((state.cover v).mpr (Or.inr (Or.inr hv))))) hv
  have advance : ∀ fuel (f : Finset V) (p : List V) (u : Finset V),
      2 * u.card + p.length = fuel → Frontier E s f p u →
      (p.getLast? = some r ∨ p = [] ∧ r ∈ f) → Cut ∨ Passed p u := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro f p u hf state rooted
      cases p with
      | nil =>
        obtain rfl := exhausted state (rooted.resolve_left (by simp)).2
        refine Or.inr ⟨by simp, ?_⟩
        intro h hh hz
        simp at hz
        omega
      | cons v p =>
        have hroot : (v :: p).getLast? = some r :=
          rooted.resolve_right (fun h => List.cons_ne_nil _ _ h.1)
        by_cases hNext : ∃ w ∈ u, E v w
        · obtain ⟨w, hw, he⟩ := hNext
          have hnext : ∀ a ∈ (v :: p).head?, E a w := by simpa using he
          have hlast : (w :: v :: p).getLast? = some r := by simpa using hroot
          have hless : 2 * (u.erase w).card + (w :: v :: p).length < fuel := by
            have hpos := Finset.card_pos.mpr ⟨w, hw⟩
            rw [Finset.card_erase_of_mem hw]
            simp only [List.length_cons] at hf ⊢
            omega
          rcases ih _ hless f (w :: v :: p) (u.erase w) rfl
              (state.push hw hnext) (Or.inl hlast) with cut | rest
          · exact Or.inl cut
          · exact afterPush state hw hnext hlast rest
        · have hclosed : ∀ w ∈ u, ¬ E v w := fun w hw he => hNext ⟨w, hw, he⟩
          have hroot' : p.getLast? = some r ∨ p = [] ∧ r ∈ insert v f := by
            cases p with
            | nil =>
              have eq : v = r := by simpa using hroot
              exact Or.inr ⟨rfl, by simp [eq]⟩
            | cons w p => exact Or.inl (by simpa using hroot)
          have hless : 2 * u.card + p.length < fuel := by simp only [List.length_cons] at hf; omega
          rcases ih _ hless (insert v f) p u rfl (state.pop hclosed) hroot' with cut | rest
          · exact Or.inl cut
          · apply decideHere state (rest.2.mono ?_)
            intro w hw
            rcases Finset.mem_union.mp hw with hw | hw
            · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
                (List.mem_cons_of_mem _ (List.mem_toFinset.mp hw)))
            · exact Finset.mem_union_right _ hw
  have initial : Frontier E s ∅ [] s :=
    ⟨by simp [DirectedPath], by simp, by simp, by simp, by simp, by simp, by simp⟩
  rcases advance _ ∅ [r] (s.erase r) rfl (initial.push hr (by simp)) (Or.inl rfl) with cut | rest
  · exact cut
  · rcases afterPush initial hr (by simp) rfl rest with cut | impossible
    · exact cut
    · exact (Nat.not_lt_zero _ (impossible.1 (Finset.card_pos.mpr ⟨r, hr⟩))).elim

end DirectedPath
end Green88
