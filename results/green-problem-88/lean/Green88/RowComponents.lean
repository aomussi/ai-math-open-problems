module

public import Green88.PathClock
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Green88
open Relation

namespace DirectedPath

theorem append_edge {V : Type*} {E : V → V → Prop} {p q : List V} {x y : V}
    (hp : DirectedPath E p) (hq : DirectedPath E q) (hd : p.Disjoint q)
    (hx : p.getLast? = some x) (hy : q.head? = some y) (hxy : E x y) :
    DirectedPath E (p ++ q) := by
  apply append_of_disjoint hp hq hd
  intro a ha b hb
  rw [hx, Option.mem_some_iff] at ha
  rw [hy, Option.mem_some_iff] at hb
  simpa only [ha, hb] using hxy

/-- A reachable vertex can be reached along a simple path. -/
theorem of_reachable {V : Type*} {E : V → V → Prop} {x y : V}
    (h : ReflTransGen E x y) :
    ∃ p : List V, DirectedPath E p ∧ p.head? = some x ∧ p.getLast? = some y := by
  classical
  induction h with
  | refl => exact ⟨[x], by simp [DirectedPath], rfl, rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨p, hp, hfirst, hlast⟩ := ih
    by_cases hmem : v ∈ p
    · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
      let q := p.take (j+1)
      have hlen : q.length = j+1 := by
        simp [q, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
      have hz : 0 < q.length := by omega
      refine ⟨q, ⟨hp.1.sublist (List.take_sublist _ _), hp.2.take _⟩, ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hz]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < p.length)] at hfirst
        simpa only [q, List.getElem_take] using hfirst
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [q, hlen, he]
    · have hne : p ≠ [] := by
        intro e
        simp [e] at hfirst
      have hd : p.Disjoint [v] := by
        simpa only [List.disjoint_singleton] using hmem
      exact ⟨p ++ [v], append_edge hp (by simp [DirectedPath]) hd hlast rfl huv,
        (List.head?_append_of_ne_nil _ hne).trans hfirst, by simp⟩

theorem reachable_from_head {V : Type*} {E : V → V → Prop} {p : List V} {x v : V}
    (h : p.IsChain E) (hx : p.head? = some x) (hv : v ∈ p) : ReflTransGen E x v := by
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hx
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ReflTransGen.refl
  · have hc := List.isChain_iff_pairwise.mp (h.imp (fun _ _ e => ReflTransGen.single e))
    exact (List.pairwise_cons.mp hc).1 _ hv

theorem reachable_to_last {V : Type*} {E : V → V → Prop} {p : List V} {y v : V}
    (h : p.IsChain E) (hy : p.getLast? = some y) (hv : v ∈ p) : ReflTransGen E v y := by
  have hrev : p.reverse.IsChain (flip E) := List.isChain_reverse.mpr h
  have hy' : p.reverse.head? = some y := by simpa using hy
  have hv' : v ∈ p.reverse := List.mem_reverse.mpr hv
  exact (reachable_from_head hrev hy' hv').swap

end DirectedPath

namespace PathClock

variable {R : Type*} {length : ℕ} (E : Vertex R length → Vertex R length → Prop)

abbrev OnRow (r : R) : Fin length → Fin length → Prop := fun i j => E (r,i) (r,j)

def SameComponent (r : R) (i j : Fin length) : Prop :=
  ReflTransGen (OnRow E r) i j ∧ ReflTransGen (OnRow E r) j i

namespace SameComponent

variable {E} {r : R} {i j h : Fin length}

theorem refl (i : Fin length) : SameComponent E r i i := ⟨.refl, .refl⟩

theorem symm (hij : SameComponent E r i j) : SameComponent E r j i := ⟨hij.2, hij.1⟩

theorem trans (hij : SameComponent E r i j) (hjh : SameComponent E r j h) :
    SameComponent E r i h := ⟨hij.1.trans hjh.1, hjh.2.trans hij.2⟩

end SameComponent

theorem row_reachable {E} (steps : Steps E) (r : R) {i j : Fin length} (h : i ≤ j) :
    ReflTransGen (OnRow E r) i j := by
  have aux (n : ℕ) : ∀ j : Fin length, j.val = n → i ≤ j →
      ReflTransGen (OnRow E r) i j := by
    induction n with
    | zero =>
      intro j hj hij
      have : i = j := Fin.ext (by change i.val ≤ j.val at hij; omega)
      subst j
      exact .refl
    | succ n ih =>
      intro j hj hij
      by_cases eq : i = j
      · subst j
        exact .refl
      have hij' : i.val < j.val := (lt_of_le_of_ne hij eq : i < j)
      have hlt : n+1 < length := by rw [← hj]; exact j.isLt
      have pred := ih (⟨n, by omega⟩ : Fin length) rfl (by change i.val ≤ n; omega)
      have arc := steps r n hlt
      have hval : (⟨n+1, hlt⟩ : Fin length) = j := Fin.ext hj.symm
      exact pred.tail (show OnRow E r _ j from hval ▸ arc)
  exact aux j.val j rfl h

noncomputable def component (v : Vertex R length) : Finset (Fin length) := by
  classical
  exact Finset.univ.filter (SameComponent E v.1 v.2)

@[simp] theorem mem_component {v : Vertex R length} {j : Fin length} :
    j ∈ component E v ↔ SameComponent E v.1 v.2 j := by
  classical
  simp [component]

theorem component_nonempty (v : Vertex R length) : (component E v).Nonempty :=
  ⟨v.2, (mem_component E).mpr (SameComponent.refl _)⟩

noncomputable def firstIndex (v : Vertex R length) : Fin length :=
  (component E v).min' (component_nonempty E v)

noncomputable def lastIndex (v : Vertex R length) : Fin length :=
  (component E v).max' (component_nonempty E v)

theorem firstIndex_mem (v : Vertex R length) : firstIndex E v ∈ component E v :=
  Finset.min'_mem _ _

theorem lastIndex_mem (v : Vertex R length) : lastIndex E v ∈ component E v :=
  Finset.max'_mem _ _

theorem firstIndex_le {v : Vertex R length} {j : Fin length} (hj : j ∈ component E v) :
    firstIndex E v ≤ j := Finset.min'_le _ _ hj

theorem le_lastIndex {v : Vertex R length} {j : Fin length} (hj : j ∈ component E v) :
    j ≤ lastIndex E v := Finset.le_max' _ _ hj

theorem component_eq {r : R} {i j : Fin length} (h : SameComponent E r i j) :
    component E (r,i) = component E (r,j) := by
  ext x
  simp only [mem_component]
  exact ⟨h.symm.trans, h.trans⟩

noncomputable def leader (v : Vertex R length) : Vertex R length := (v.1, firstIndex E v)

theorem leader_eq_iff {r : R} {i j : Fin length} :
    leader E (r,i) = leader E (r,j) ↔ SameComponent E r i j := by
  constructor
  · intro he
    have hi := (mem_component E).mp (firstIndex_mem E (r,i))
    have hj := (mem_component E).mp (firstIndex_mem E (r,j))
    have hf : firstIndex E (r,i) = firstIndex E (r,j) := congrArg Prod.snd he
    exact hi.trans (hf ▸ hj).symm
  · intro h
    have eq := component_eq E h
    change (r, firstIndex E (r,i)) = (r, firstIndex E (r,j))
    apply Prod.ext (by rfl)
    exact le_antisymm (firstIndex_le E (eq.symm ▸ firstIndex_mem E (r,j)))
      (firstIndex_le E (eq ▸ firstIndex_mem E (r,i)))

theorem lastIndex_eq_of_leader_eq {r : R} {i j : Fin length}
    (h : leader E (r,i) = leader E (r,j)) :
    lastIndex E (r,i) = lastIndex E (r,j) := by
  have eq := component_eq E ((leader_eq_iff E).mp h)
  exact le_antisymm (le_lastIndex E (eq ▸ lastIndex_mem E (r,i)))
    (le_lastIndex E (eq.symm ▸ lastIndex_mem E (r,j)))

theorem leader_idem (v : Vertex R length) : leader E (leader E v) = leader E v := by
  rcases v with ⟨r,i⟩
  exact (leader_eq_iff E).mpr ((mem_component E).mp (firstIndex_mem E (r,i))).symm

theorem component_of_between {E} (steps : Steps E) {r : R} {i j : Fin length}
    (hlo : firstIndex E (r,i) ≤ j) (hhi : j ≤ lastIndex E (r,i)) :
    j ∈ component E (r,i) := by
  have hl := (mem_component E).mp (firstIndex_mem E (r,i))
  have hh := (mem_component E).mp (lastIndex_mem E (r,i))
  exact (mem_component E).mpr ⟨hl.1.trans (row_reachable steps r hlo),
    (row_reachable steps r hhi).trans hh.2⟩

theorem components_ordered {E} (steps : Steps E) {r : R} {i j : Fin length}
    (hij : i ≤ j) (hneq : leader E (r,i) ≠ leader E (r,j)) :
    lastIndex E (r,i) < firstIndex E (r,j) := by
  by_contra! hn
  have hl := (mem_component E).mp (firstIndex_mem E (r,j))
  have hh := (mem_component E).mp (lastIndex_mem E (r,i))
  exact hneq ((leader_eq_iff E).mpr ⟨row_reachable steps r hij,
    hl.1.trans ((row_reachable steps r hn).trans hh.2)⟩)

theorem edge_lt_in_row {E} (steps : Steps E) {r : R} {i j : Fin length}
    (he : E (r,i) (r,j)) (hneq : leader E (r,i) ≠ leader E (r,j)) : i < j := by
  by_contra! hle
  exact hneq ((leader_eq_iff E).mpr ⟨.single he, row_reachable steps r hle⟩)

theorem path_inside_component {r : R} {z i j : Fin length}
    (hi : i ∈ component E (r,z)) (hj : j ∈ component E (r,z)) :
    ∃ p : List (Vertex R length), DirectedPath E p ∧ p.head? = some (r,i) ∧
      p.getLast? = some (r,j) ∧ ∀ u ∈ p, u.1 = r ∧ u.2 ∈ component E (r,z) := by
  have hi' := (mem_component E).mp hi
  have hj' := (mem_component E).mp hj
  have hr := hi'.symm.trans hj'
  obtain ⟨q, hq, hhead, hlast⟩ := DirectedPath.of_reachable hr.1
  let f : Fin length → Vertex R length := fun a => (r,a)
  refine ⟨q.map f, ⟨hq.1.map (fun _ _ h => congrArg Prod.snd h),
    (List.isChain_map f).mpr hq.2⟩, by simp [hhead, f], by simp [hlast, f], ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  refine ⟨rfl, (mem_component E).mpr ⟨?_, ?_⟩⟩
  · exact hi'.1.trans (DirectedPath.reachable_from_head hq.2 hhead hv)
  · exact (DirectedPath.reachable_to_last hq.2 hlast hv).trans hj'.2

end PathClock
end Green88
