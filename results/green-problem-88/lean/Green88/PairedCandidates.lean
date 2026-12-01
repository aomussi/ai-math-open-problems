module

public import Green88.MatchedSplice
public import Green88.IntervalCandidates
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace Green88.VariablePathClock.Schedule

open Finset DirectedPath

variable {R : Type*} {length : R → ℕ} {k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop} (clock : Schedule E k)

def Inbound (s : ℝ) (c x : Vertex R length) : Prop :=
  x.1 ≠ c.1 ∧ clock.SourceGood s x ∧ ∃ e, leader E e = leader E c ∧ E x e

def Outbound (s : ℝ) (c y : Vertex R length) : Prop :=
  y.1 ≠ c.1 ∧ clock.TargetGood s y ∧ ∃ f, leader E f = leader E c ∧ E f y

noncomputable def lateCandidates [Fintype R] (s : ℝ) (keep : R → Prop) :
    Finset (Vertex R length) := by
  classical
  exact univ.filter fun v => keep v.1 ∧ clock.SourceGood s v ∧
    ¬ ∃ x, keep x.1 ∧ clock.Inbound s v x ∧ clock.time v ≤ clock.time x

noncomputable def earlyCandidates [Fintype R] (s : ℝ) (keep : R → Prop) :
    Finset (Vertex R length) := by
  classical
  exact univ.filter fun u => keep u.1 ∧ clock.TargetGood s u ∧
    ¬ ∃ y, keep y.1 ∧ clock.Outbound s u y ∧ clock.time y ≤ clock.time u

@[simp] theorem mem_lateCandidates [Fintype R] {s : ℝ} {keep : R → Prop} {v : Vertex R length} :
    v ∈ clock.lateCandidates s keep ↔ keep v.1 ∧ clock.SourceGood s v ∧
      ¬ ∃ x, keep x.1 ∧ clock.Inbound s v x ∧ clock.time v ≤ clock.time x := by
  classical
  simp [lateCandidates]

@[simp] theorem mem_earlyCandidates [Fintype R] {s : ℝ} {keep : R → Prop} {u : Vertex R length} :
    u ∈ clock.earlyCandidates s keep ↔ keep u.1 ∧ clock.TargetGood s u ∧
      ¬ ∃ y, keep y.1 ∧ clock.Outbound s u y ∧ clock.time y ≤ clock.time u := by
  classical
  simp [earlyCandidates]

theorem inbound_leader {s : ℝ} {c x : Vertex R length} :
    clock.Inbound s (leader E c) x ↔ clock.Inbound s c x := by
  rw [Inbound, Inbound, leader_idem]
  rfl

theorem outbound_leader {s : ℝ} {c y : Vertex R length} :
    clock.Outbound s (leader E c) y ↔ clock.Outbound s c y := by
  rw [Outbound, Outbound, leader_idem]
  rfl

end Green88.VariablePathClock.Schedule

namespace Green88.ColoredTournament

open Finset DirectedPath VariablePathClock

variable {R : Type*} [Fintype R] {length : R → ℕ}

theorem late_candidate_count (T : ColoredTournament (Vertex R length))
    (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i))
    (clock : Schedule (T.avoid 0) (n 0)) (s : ℝ) (keep : R → Prop) :
    (clock.lateCandidates s keep).card ≤ 2 * boxMaximum n := by
  classical
  let sources (B : Vertex R length) := univ.filter (fun x => keep x.1 ∧ clock.Inbound s B x)
  let l (B : Vertex R length) :=
    max (clock.lower B) ((sources B).sup (fun x => clock.time x+1))
  apply count_interval_candidates T n hb (clock.lateCandidates s keep)
    (leader (T.avoid 0)) clock.time l
  · intro v hv
    have hm := clock.mem_lateCandidates.mp hv
    refine ⟨(Nat.succ_le_of_lt (clock.lower_pos _)).trans (le_max_left _ _), max_le ?_ ?_⟩
    · rw [(clock.span_same (leader_idem _ v)).1]
      exact (clock.in_span v).1
    · apply Finset.sup_le_iff.mpr
      intro x hx
      obtain ⟨hk,hx'⟩ := (mem_filter.mp hx).2
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => hm.2.2
        ⟨x,hk,clock.inbound_leader.mp hx',h⟩))
  · exact fun v _ => clock.time_cap v
  · intro u hu v hv he ht
    have hrow := congrArg (fun v : Vertex R length => v.1) he
    exact clock.eq_of_row_time hrow ht
  · intro u hu v hv he hne
    by_cases hrow : u.1 = v.1
    · have h := (clock.in_span u).2.trans_lt (clock.span_forward hrow he hne)
      rw [← (clock.span_same (leader_idem _ v)).1] at h
      exact h.trans_le (le_max_left _ _)
    · have hm := clock.mem_lateCandidates.mp hu
      have hx : u ∈ sources (leader (T.avoid 0) v) := mem_filter.mpr ⟨mem_univ _,hm.1,
        clock.inbound_leader.mpr ⟨hrow,hm.2.1,v,rfl,he⟩⟩
      exact (Finset.le_sup (f := fun x => clock.time x+1) hx).trans (le_max_right _ _)

private def reverseEdges {V : Type*} (T : ColoredTournament V) : ColoredTournament V :=
  ⟨flip T.edge, flip T.color, fun u v h => (T.total u v h).symm, fun u v => T.asymm v u⟩

private theorem reverse_bound {V : Type*} (T : ColoredTournament V) {i : Fin 3} {n : ℕ}
    (h : PathBound (T.avoid i) n) : PathBound ((reverseEdges T).avoid i) n := by
  intro p hp
  have hh : DirectedPath (T.avoid i) p.reverse := ⟨List.nodup_reverse.mpr hp.1, List.isChain_reverse.mpr hp.2⟩
  simpa only [List.length_reverse] using h _ hh

theorem early_candidate_count (T : ColoredTournament (Vertex R length))
    (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i))
    (clock : Schedule (T.avoid 0) (n 0)) (s : ℝ) (keep : R → Prop) :
    (clock.earlyCandidates s keep).card ≤ 2 * boxMaximum n := by
  classical
  let time' (v : Vertex R length) := n 0+1-clock.time v
  let targets (B : Vertex R length) := univ.filter (fun y => keep y.1 ∧ clock.Outbound s B y)
  let l (B : Vertex R length) :=
    max (n 0+1-clock.upper B) ((targets B).sup (fun x => time' x+1))
  apply count_interval_candidates (reverseEdges T) n (fun i => reverse_bound T (hb i))
    (clock.earlyCandidates s keep) (leader (T.avoid 0)) time' l
  · intro v hv
    have hm := clock.mem_earlyCandidates.mp hv
    have hcap := clock.upper_cap (leader (T.avoid 0) v)
    refine ⟨(show 1 ≤ n 0+1-clock.upper (leader (T.avoid 0) v) by omega).trans
        (le_max_left _ _), max_le ?_ ?_⟩
    · rw [(clock.span_same (leader_idem _ v)).2]
      exact Nat.sub_le_sub_left (clock.in_span v).2 _
    · apply Finset.sup_le_iff.mpr
      intro y hy
      obtain ⟨hk,hy'⟩ := (mem_filter.mp hy).2
      have hlt : clock.time v < clock.time y :=
        lt_of_not_ge (fun h => hm.2.2 ⟨y,hk,clock.outbound_leader.mp hy',h⟩)
      have ht := clock.time_cap y
      change n 0+1-clock.time y+1 ≤ n 0+1-clock.time v
      omega
  · intro v hv
    have ht := clock.time_pos v
    change n 0+1-clock.time v ≤ n 0
    omega
  · intro u hu v hv he ht
    have hu' := clock.time_cap u
    have hv' := clock.time_cap v
    change n 0+1-clock.time u = n 0+1-clock.time v at ht
    have hrow := congrArg (fun v : Vertex R length => v.1) he
    exact clock.eq_of_row_time hrow (by omega)
  · intro u hu v hv he hne
    change T.avoid 0 v u at he
    by_cases hrow : u.1 = v.1
    · have upper := clock.span_forward hrow.symm he hne.symm
      have low := (clock.in_span u).1
      have hcap := clock.time_cap u
      have hc : time' u < n 0+1-clock.upper v := by dsimp [time']; omega
      rw [← (clock.span_same (leader_idem _ v)).2] at hc
      exact hc.trans_le (le_max_left _ _)
    · have hm := clock.mem_earlyCandidates.mp hu
      have hy : u ∈ targets (leader (T.avoid 0) v) := mem_filter.mpr ⟨mem_univ _,hm.1,
        clock.outbound_leader.mpr ⟨hrow,hm.2.1,v,rfl,he⟩⟩
      exact (Finset.le_sup (f := fun x => time' x+1) hy).trans (le_max_right _ _)

end Green88.ColoredTournament
