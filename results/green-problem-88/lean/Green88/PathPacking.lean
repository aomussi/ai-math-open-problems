module

public import Green88.PathWindows
public import Green88.IntervalEmbedding

@[expose] public section

namespace Green88.ColoredTournament

open Finset DirectedPath PathClock

variable {R : Type*} [Fintype R] [DecidableEq R] {length : ℕ}

private theorem card_windows_le (T : ColoredTournament (Vertex R length))
    (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i))
    (clock : Schedule (T.avoid 0) (n 0)) (s : Finset (Vertex R length))
    (hsub : s ⊆ clock.rawCandidates)
    (hforward : ∀ u ∈ s, ∀ v ∈ s, T.avoid 0 u v →
      leader (T.avoid 0) u ≠ leader (T.avoid 0) v →
      (clock.window (leader (T.avoid 0) u)).stop ≤ (clock.window (leader (T.avoid 0) v)).start) :
    s.card ≤ boxMaximum n := by
  classical
  let label := leader (T.avoid 0)
  let key := Fintype.equivFin (Vertex R length)
  let block (v : Vertex R length) := (key (label v)).val
  have hlabel {u v : Vertex R length} (h : block u = block v) : label u = label v :=
    key.injective (Fin.ext h)
  let J : IntervalAssignment (T.avoid 0) s (n 0) :=
    { block := block
      start := fun v => (clock.window (label v)).start
      stop := fun v => (clock.window (label v)).stop
      proper := fun v _ => ⟨(clock.window_bounds (label v)).2.2.2.1,
        (clock.window_bounds (label v)).2.2.2.2.1.trans (clock.upper_cap _)⟩
      same := by
        intro u hu v hv he
        rw [hlabel he]
        exact ⟨rfl, rfl⟩
      room := by
        intro v hv
        let slots := (clock.window (label v)).slots
        have h : (s.filter fun u => block u = block v) ⊆
            univ.filter (fun u : Vertex R length => u.1 = (label v).1 ∧ clock.time u ∈ slots) := by
          intro u hu
          obtain ⟨huS, he⟩ := mem_filter.mp hu
          have hkey := hlabel he
          have hr := congrArg (fun w : Vertex R length => w.1) hkey
          have hrow : u.1 = (label v).1 := hr
          have ht := clock.mem_rawCandidates.mp (hsub huS)
          change clock.time u ∈ (clock.window (label u)).slots at ht
          rw [hkey] at ht
          exact mem_filter.mpr ⟨mem_univ _, hrow, ht⟩
        have hlim := card_le_card h
        rw [clock.card_row_times] at hlim
        refine hlim.trans ((card_le_card inter_subset_left).trans ?_)
        rw [(clock.window_bounds (label v)).2.1, (clock.window_bounds (label v)).2.2.2.2.2]
      forward := fun u hu v hv he hn =>
        hforward u hu v hv he (fun heq => hn (congrArg (fun z => (key z).val) heq)) }
  obtain ⟨S, hS, hR, hC⟩ := J.comparable_rectangle T
    (T.induced_path_bound s 1 (hb 1)) (T.induced_path_bound s 2 (hb 2))
  have hn : ![n 0,n 1,n 2] = n := by funext i; fin_cases i <;> rfl
  rw [hn] at hR
  exact le_boxMaximum ⟨S, hS, hR, hC⟩

/-- Uniform disjoint path families obey the packing bound used by the
constant-factor comparison. -/
theorem pack_uniform_paths_zero (T : ColoredTournament (Vertex R length))
    (n : Fin 3 → ℕ) (hb : ∀ i, PathBound (T.avoid i) (n i))
    (steps : Steps (T.avoid 0)) :
    Fintype.card R * length ≤
      30 * boxMaximum n + 47 * (Fintype.card R * (n 0 - length)) := by
  classical
  let clock : Schedule (T.avoid 0) (n 0) := ⟨steps, hb 0⟩
  let label := leader (T.avoid 0)
  have hl : clock.lateCandidates.card ≤ boxMaximum n := by
    apply card_windows_le T n hb clock clock.lateCandidates
    · intro v hv
      exact clock.mem_rawCandidates.mpr (clock.mem_lateCandidates.mp hv).1
    · intro u hu v hv he hne
      by_cases hrow : u.1 = v.1
      · exact clock.same_row_window_forward hrow he hne
      obtain ⟨hus, hul, hug⟩ := clock.mem_lateCandidates.mp hu
      obtain ⟨hvs, hvl, _⟩ := clock.mem_lateCandidates.mp hv
      have h1 := (clock.late_slots hul hus).1
      have h2 := (clock.late_slots hvl hvs).2
      have hlt : clock.time u < clock.middle (label v) := by
        by_contra! hn
        exact hvl ⟨u, hrow, hug, hn, v, (leader_idem _ v).symm, he⟩
      change (clock.window (label u)).stop ≤ clock.time u at h1
      change clock.middle (label v) ≤ (clock.window (label v)).start+1 at h2
      change (clock.window (label u)).stop ≤ (clock.window (label v)).start
      omega
  obtain ⟨bits, hbits⟩ := exists_keep_quarter clock.earlyCandidates Prod.fst
    (fun v => (clock.entrance (label v)).1) (by
      intro v hv
      exact (clock.entrance_spec (clock.mem_earlyCandidates.mp hv).2.1).1.symm)
  let selected := clock.earlyCandidates.filter
    (fun v => bits v.1 = false ∧ bits (clock.entrance (label v)).1 = true)
  have hs : selected.card ≤ boxMaximum n := by
    apply card_windows_le T n hb clock selected
    · intro v hv
      exact clock.mem_rawCandidates.mpr (clock.mem_earlyCandidates.mp (mem_filter.mp hv).1).1
    · intro u hu v hv he hne
      by_cases hrow : u.1 = v.1
      · exact clock.same_row_window_forward hrow he hne
      obtain ⟨huEarly, _, hxBit⟩ := mem_filter.mp hu
      obtain ⟨hvEarly, hvBit, _⟩ := mem_filter.mp hv
      obtain ⟨hvslot, hvhas, hvg⟩ := clock.mem_earlyCandidates.mp hvEarly
      exact clock.early_edge_forward (clock.mem_earlyCandidates.mp huEarly).2.1
        hvhas hvslot hvg hrow hvBit hxBit he
  have h := clock.candidates_lower
  rw [Fintype.card_prod, Fintype.card_fin] at h
  change clock.earlyCandidates.card ≤ 4 * selected.card at hbits
  omega

theorem pack_uniform_paths (T : ColoredTournament (Vertex R length))
    (n : Fin 3 → ℕ) (hb : ∀ j, PathBound (T.avoid j) (n j)) (i : Fin 3)
    (steps : Steps (T.avoid i)) :
    Fintype.card R * length ≤
      30 * boxMaximum n + 47 * (Fintype.card R * (n i - length)) := by
  let e := Equiv.swap i (0 : Fin 3)
  have hzero : e.symm 0 = i := by simp [e]
  have hsteps : Steps ((T.recolor e).avoid 0) := by rw [avoid_recolor, hzero]; exact steps
  have he (j : Fin 3) : PathBound ((T.recolor e).avoid j) (n (e.symm j)) := by
    rw [avoid_recolor]
    exact hb _
  simpa only [boxMaximum_permute, hzero] using
    pack_uniform_paths_zero (T.recolor e) (fun j => n (e.symm j)) he hsteps

end Green88.ColoredTournament
