module

public import Green88.VariablePathClock
public import Green88.RowComponents

@[expose] public section

namespace Green88.VariablePathClock

open Finset

variable {R : Type*} {length : R → ℕ}
variable (E : Vertex R length → Vertex R length → Prop)

abbrev toVertex (r : R) (v : PathClock.Vertex Unit (length r)) :
    Vertex R length := ⟨r, v.2⟩

abbrev onRow (r : R) :
    PathClock.Vertex Unit (length r) → PathClock.Vertex Unit (length r) → Prop :=
  fun a b => E (toVertex r a) (toVertex r b)

private theorem rowSteps (steps : Steps E) (r : R) : PathClock.Steps (onRow E r) :=
  fun _ j h => steps r j h

/-- Use the first index of the strongly connected component on the vertex's row. -/
noncomputable def leader (v : Vertex R length) : Vertex R length :=
  toVertex v.1 (PathClock.leader (onRow E v.1) ((), v.2))

noncomputable def lastIndex (v : Vertex R length) : Fin (length v.1) :=
  PathClock.lastIndex (onRow E v.1) ((), v.2)

private theorem toVertex_injective (r : R) : Function.Injective (toVertex (length := length) r) := by
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ e
  congr 1
  exact Fin.ext (congrArg (fun u : Vertex R length => u.2.val) e)

theorem leader_idem (v : Vertex R length) : leader E (leader E v) = leader E v := by
  rcases v with ⟨r, i⟩
  exact congrArg (toVertex r) (PathClock.leader_idem (onRow E r) ((),i))

namespace Schedule

variable {E} {k : ℕ} (clock : Schedule E k)

noncomputable def lower (v : Vertex R length) : ℕ := clock.time (leader E v)
noncomputable def upper (v : Vertex R length) : ℕ := clock.time ⟨v.1, lastIndex E v⟩

theorem time_le_of_index_le {r : R} {i j : Fin (length r)} (h : i ≤ j) :
    clock.time ⟨r,i⟩ ≤ clock.time ⟨r,j⟩ :=
  (show StrictMono (fun x : Fin (length r) => clock.time ⟨r,x⟩) from
    fun _ _ ht => clock.time_strict ht).monotone h

theorem lower_pos (v : Vertex R length) : 0 < clock.lower v := clock.time_pos _
theorem upper_cap (v : Vertex R length) : clock.upper v ≤ k := clock.time_cap _

theorem in_span (v : Vertex R length) : clock.lower v ≤ clock.time v ∧ clock.time v ≤ clock.upper v := by
  rcases v with ⟨r,j⟩
  have hj := (PathClock.mem_component (onRow E r) (v := ((),j))).mpr
    (PathClock.SameComponent.refl j)
  exact ⟨clock.time_le_of_index_le (PathClock.firstIndex_le _ hj),
    clock.time_le_of_index_le (PathClock.le_lastIndex _ hj)⟩

theorem mem_span_iff (v u : Vertex R length) :
    leader E u = leader E v ↔
      u.1 = v.1 ∧ clock.time u ∈ Icc (clock.lower v) (clock.upper v) := by
  rcases v with ⟨r,i⟩
  rcases u with ⟨s,j⟩
  constructor
  · intro he
    have hr : s = r := congrArg Sigma.fst he
    subst s
    have hc := (PathClock.leader_eq_iff (onRow E r)).mp ((toVertex_injective r) he)
    have hcomp : j ∈ PathClock.component (onRow E r) ((),i) :=
      (PathClock.mem_component _).mpr hc.symm
    exact ⟨rfl, mem_Icc.mpr ⟨clock.time_le_of_index_le (PathClock.firstIndex_le _ hcomp),
      clock.time_le_of_index_le (PathClock.le_lastIndex _ hcomp)⟩⟩
  · rintro ⟨he, ht⟩
    change s = r at he
    subst s
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
    have ha : PathClock.firstIndex (onRow E r) ((),i) ≤ j := by
      by_contra! h
      exact (not_lt_of_ge hlo) (clock.time_strict h)
    have hb : j ≤ PathClock.lastIndex (onRow E r) ((),i) := by
      by_contra! h
      exact (not_lt_of_ge hhi) (clock.time_strict h)
    apply congrArg (toVertex r)
    exact (PathClock.leader_eq_iff _).mpr
      ((PathClock.mem_component _).mp (PathClock.component_of_between (rowSteps E clock.steps r) ha hb)).symm

theorem span_same {u v : Vertex R length} (h : leader E u = leader E v) :
    clock.lower u = clock.lower v ∧ clock.upper u = clock.upper v := by
  refine ⟨congrArg clock.time h, ?_⟩
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  have hr : r = s := congrArg Sigma.fst h
  subst s
  have e := PathClock.lastIndex_eq_of_leader_eq (onRow E r) ((toVertex_injective r) h)
  exact congrArg (fun x : Fin (length r) => clock.time ⟨r,x⟩) e

theorem disjoint_spans {u v : Vertex R length} (hr : u.1 = v.1)
    (hne : leader E u ≠ leader E v) : clock.upper u < clock.lower v ∨ clock.upper v < clock.lower u := by
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  change r = s at hr
  subst s
  have hn : PathClock.leader (onRow E r) ((),i) ≠ PathClock.leader (onRow E r) ((),j) :=
    fun h => hne (congrArg (toVertex r) h)
  rcases le_total i j with h | h
  · exact Or.inl (clock.time_strict (PathClock.components_ordered (rowSteps E clock.steps r) h hn))
  · exact Or.inr (clock.time_strict (PathClock.components_ordered (rowSteps E clock.steps r) h hn.symm))

theorem span_forward {u v : Vertex R length} (hr : u.1 = v.1) (he : E u v)
    (hne : leader E u ≠ leader E v) : clock.upper u < clock.lower v := by
  rcases u with ⟨r,i⟩
  rcases v with ⟨s,j⟩
  change r = s at hr
  subst s
  have hn : PathClock.leader (onRow E r) ((),i) ≠ PathClock.leader (onRow E r) ((),j) :=
    fun h => hne (congrArg (toVertex r) h)
  have hi := PathClock.edge_lt_in_row (rowSteps E clock.steps r)
    (show onRow E r ((),i) ((),j) from he) hn
  exact clock.time_strict (PathClock.components_ordered (rowSteps E clock.steps r) hi.le hn)

theorem path_inside {c e f : Vertex R length}
    (he : leader E e = leader E c) (hf : leader E f = leader E c) :
    ∃ p : List (Vertex R length), DirectedPath E p ∧ p.head? = some e ∧
      p.getLast? = some f ∧ ∀ u ∈ p, u.1 = c.1 ∧
        clock.time u ∈ Icc (clock.lower c) (clock.upper c) := by
  rcases c with ⟨r,i⟩
  rcases e with ⟨s,j⟩
  rcases f with ⟨t,l⟩
  have hs : s = r := congrArg Sigma.fst he
  have ht : t = r := congrArg Sigma.fst hf
  subst s
  subst t
  have hi := (PathClock.mem_component (onRow E r) (v := ((),i)) (j := j)).mpr
    ((PathClock.leader_eq_iff _).mp (toVertex_injective r he)).symm
  have hj := (PathClock.mem_component (onRow E r) (v := ((),i)) (j := l)).mpr
    ((PathClock.leader_eq_iff _).mp (toVertex_injective r hf)).symm
  obtain ⟨p, hp, hhead, hlast, hm⟩ := PathClock.path_inside_component (onRow E r) hi hj
  refine ⟨p.map (toVertex r), ⟨hp.1.map (toVertex_injective r), (List.isChain_map _).mpr hp.2⟩,
    by simp [hhead], by simp [hlast], ?_⟩
  intro u hu
  obtain ⟨⟨⟨⟩, j⟩, hj, rfl⟩ := List.mem_map.mp hu
  apply (clock.mem_span_iff _ _).mp
  apply congrArg (toVertex r)
  exact (PathClock.leader_eq_iff _).mpr ((PathClock.mem_component _).mp (hm _ hj).2).symm

end Schedule
end Green88.VariablePathClock
