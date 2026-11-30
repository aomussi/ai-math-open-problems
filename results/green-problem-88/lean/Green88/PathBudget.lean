module

public import Green88.DirectedPaths
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Green88
namespace DirectedPath

variable {V : Type*} {E : V → V → Prop}

/-- A simple path with specified endpoints, all of whose vertices lie in `s`. -/
structure PathIn (E : V → V → Prop) (s : Finset V) (u v : V) (l : List V) : Prop where
  path : DirectedPath E l
  first : l.head? = some u
  last : l.getLast? = some v
  inside : ∀ w ∈ l, w ∈ s

namespace PathIn

private theorem single {s : Finset V} {v : V} (hv : v ∈ s) : PathIn E s v v [v] :=
  ⟨by simp [DirectedPath], rfl, rfl, by simpa⟩

private theorem mono {s t : Finset V} {u v : V} {l : List V} (h : PathIn E s u v l)
    (hst : s ⊆ t) : PathIn E t u v l :=
  ⟨h.path, h.first, h.last, fun w hw => hst (h.inside w hw)⟩

private theorem first_mem {s : Finset V} {u v : V} {l : List V}
    (h : PathIn E s u v l) : u ∈ l := by
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp h.first
  exact List.mem_cons_self ..

private theorem append {s : Finset V} {u v w : V} {l l' : List V}
    (h : PathIn E s u v l) (h' : PathIn E s v w l') (hd : l.Disjoint l'.tail) :
    PathIn E s u w (l ++ l'.tail) := by
  have hn : l ≠ [] := fun e => by have hh := h.first; simp [e] at hh
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp h'.first
  refine ⟨⟨List.nodup_append'.mpr ⟨h.path.1, (List.nodup_cons.mp h'.path.1).2, hd⟩,
    h.path.2.append h'.path.2.tail ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [h.last, Option.mem_some_iff] at hx
    exact hx ▸ h'.path.2.rel_head? hy
  · exact (List.head?_append_of_ne_nil _ hn).trans h.first
  · cases tl with
    | nil =>
      have he : v = w := by simpa using h'.last
      simpa [he] using h.last
    | cons x tl =>
      simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using h'.last
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.inside x) (fun ht => h'.inside x (List.mem_cons_of_mem _ ht))

end PathIn

/-- The path invariant for the interval recursion. The allowance at the start
of a path plus its vertex count fits by the end of the path. -/
structure PathBudget (E : V → V → Prop) (s : Finset V) (L : ℕ) where
  start : V → ℕ
  stop : V → ℕ
  valid : ∀ v ∈ s, start v < stop v ∧ stop v ≤ L
  fits : ∀ {u v l}, PathIn E s u v l → start u + l.length ≤ stop v

namespace PathBudget

variable [DecidableEq V]
variable {s : Finset V} {L : ℕ}

private theorem path_stays_left {l : List V} {left right : Finset V} {v : V}
    (closed : ∀ x ∈ right, ∀ y ∈ left, ¬ E x y)
    (inside : ∀ w ∈ l, w ∈ left ∪ right)
    (chain : l.IsChain E) (last : l.getLast? = some v) (hv : v ∈ left) :
    ∀ w ∈ l, w ∈ left := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      have eq : a = v := by simpa using last
      simpa [eq] using hv
    | cons b l =>
      have tail : ∀ w ∈ b :: l, w ∈ left :=
        ih (fun w hw => inside w (List.mem_cons_of_mem _ hw)) chain.tail (by simpa using last)
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rcases Finset.mem_union.mp (inside w (List.mem_cons_self ..)) with hw | hw
        · exact hw
        · exact (closed _ hw _ (tail b (List.mem_cons_self ..)) (List.isChain_cons_cons.mp chain).1).elim
      · exact tail w hw

/-- On splitting into an earlier and a later child, recompute the lower and
upper allowances from paths, enforcing the order across every crossing edge. -/
theorem split (I : PathBudget E s L) {left right : Finset V}
    (hl : left ⊆ s) (hr : right ⊆ s) (disjoint : Disjoint left right)
    (closed : ∀ x ∈ right, ∀ y ∈ left, ¬ E x y) :
    ∃ (A : PathBudget E left L) (B : PathBudget E right L),
      (∀ v ∈ left, I.start v ≤ A.start v ∧ A.stop v ≤ I.stop v) ∧
      (∀ v ∈ right, I.start v ≤ B.start v ∧ B.stop v ≤ I.stop v) ∧
      ∀ u ∈ left, ∀ v ∈ right, E u v → A.stop u ≤ B.start v := by
  classical
  let kept := left ∪ right
  have sub : kept ⊆ s := Finset.union_subset hl hr
  let Scores (ok : V → List V → Prop) (v : V) (k : ℕ) :=
    ∃ u l, PathIn E kept u v l ∧ ok v l ∧ I.start u + l.length = k
  let best (ok : V → List V → Prop) (v : V) :=
    Nat.findGreatest (Scores ok v) (I.stop v)
  let AnyPath : V → List V → Prop := fun _ _ => True
  let Enters (child : Finset V) (v : V) (l : List V) :=
    ∀ w ∈ l, w ∈ child → w = v
  have best_le (ok) (v) : best ok v ≤ I.stop v := Nat.findGreatest_le _
  have le_best {ok v u l} (hp : PathIn E kept u v l) (hok : ok v l) :
      I.start u + l.length ≤ best ok v :=
    Nat.le_findGreatest (I.fits (hp.mono sub)) ⟨u, l, hp, hok, rfl⟩
  have best_spec {ok v} (hv : v ∈ kept) (hok : ok v [v]) : Scores ok v (best ok v) :=
    Nat.findGreatest_spec (I.fits ((PathIn.single (E := E) hv).mono sub))
      ⟨v, [v], PathIn.single hv, hok, rfl⟩
  have single_enters (child : Finset V) (v : V) : Enters child v [v] := by simp [Enters]
  let update (child : Finset V) (hc : child ⊆ kept) : PathBudget E child L :=
    { start := fun v => best (Enters child) v - 1
      stop := best AnyPath
      valid := by
        intro v hv
        obtain ⟨u, l, hp, _, eq⟩ := best_spec (hc hv) (single_enters child v)
        have h := le_best (ok := AnyPath) hp trivial
        have pos := le_best (PathIn.single (E := E) (hc hv)) (single_enters child v)
        have cap := (best_le AnyPath v).trans (I.valid v (sub (hc hv))).2
        have hs : 0 < best (Enters child) v := by simpa using (Nat.zero_lt_of_lt pos)
        constructor
        · omega
        · exact cap
      fits := by
        intro u v l hp
        obtain ⟨r, initialPath, hpre, hentry, hscore⟩ := best_spec
          (hc (hp.inside _ hp.first_mem)) (single_enters child u)
        have hd : initialPath.Disjoint l.tail := by
          apply List.disjoint_left.mpr
          intro w hw hn
          obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hp.first
          have hwn : w ∈ tail := hn
          have he : w = u := hentry w hw (hp.inside w (List.mem_cons_of_mem _ hwn))
          exact (List.nodup_cons.mp hp.path.1).1 (he ▸ hwn)
        have h := le_best (ok := AnyPath) (hpre.append (hp.mono hc) hd) trivial
        have len : l.tail.length = l.length - 1 := List.length_tail
        have lpos : 0 < l.length := List.length_pos_of_mem hp.first_mem
        have ppos : 0 < initialPath.length := List.length_pos_of_mem hpre.first_mem
        simp only [List.length_append, len] at h
        omega }
  have left_sub : left ⊆ kept := Finset.subset_union_left
  have right_sub : right ⊆ kept := Finset.subset_union_right
  have nested (child : Finset V) (hc : child ⊆ kept) (v : V) (hv : v ∈ child) :
      I.start v ≤ (update child hc).start v ∧ (update child hc).stop v ≤ I.stop v := by
    have h := le_best (PathIn.single (E := E) (hc hv)) (single_enters child v)
    refine ⟨?_, best_le _ _⟩
    change I.start v ≤ best (Enters child) v - 1
    have hh : I.start v + 1 ≤ best (Enters child) v := h
    omega
  refine ⟨update left left_sub, update right right_sub,
    nested left left_sub, nested right right_sub, ?_⟩
  intro u hu v hv he
  obtain ⟨r, path, hp, _, hscore⟩ := best_spec (ok := AnyPath) (left_sub hu) trivial
  have hleft := path_stays_left closed hp.inside hp.path.2 hp.last hu
  have hn : v ∉ path := fun h => Finset.disjoint_left.mp disjoint (hleft _ h) hv
  have hu_ne : u ≠ v := fun e => Finset.disjoint_left.mp disjoint hu (e.symm ▸ hv)
  have step : PathIn E kept u v [u, v] := by
    refine ⟨⟨by simp [hu_ne], by simpa using he⟩, rfl, rfl, ?_⟩
    intro w hw
    rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl
    · exact left_sub hu
    · exact right_sub hv
  have hd : path.Disjoint [u, v].tail := by
    apply List.disjoint_left.mpr
    intro w hw hm
    have he : w = v := by simpa using hm
    exact hn (he ▸ hw)
  have hp' := hp.append step hd
  have hentry : Enters right v (path ++ [u, v].tail) := by
    intro w hw hright
    rcases List.mem_append.mp hw with hpath | hlast
    · exact (Finset.disjoint_left.mp disjoint (hleft _ hpath) hright).elim
    · simpa using hlast
  have h := le_best hp' hentry
  simp only [List.length_append, List.tail_cons, List.length_singleton] at h
  change best AnyPath u ≤ best (Enters right) v - 1
  omega

end PathBudget
end DirectedPath
end Green88
