import Green88.IntervalEmbedding
import Green88.PathBudget
import Green88.DepthFirst

namespace Green88

open DirectedPath

namespace IntervalAssignment

/-- Join assignments to disjoint earlier and later vertex sets. -/
private def join {V : Type*} [DecidableEq V] {E : V → V → Prop} {left right : Finset V}
    {d : ℕ} (P : IntervalAssignment E left d) (Q : IntervalAssignment E right d)
    (disj : Disjoint left right)
    (closed : ∀ u ∈ right, ∀ v ∈ left, ¬ E u v)
    (cross : ∀ u ∈ left, ∀ v ∈ right, E u v → P.stop u ≤ Q.start v) :
    IntervalAssignment E (left ∪ right) d := by
  let tag (v : V) := if v ∈ left then 2 * P.block v else 2 * Q.block v + 1
  let a (v : V) := if v ∈ left then P.start v else Q.start v
  let b (v : V) := if v ∈ left then P.stop v else Q.stop v
  have notLeft {v : V} (h : v ∈ right) : v ∉ left := fun hl => Finset.disjoint_left.mp disj hl h
  have sameSide {u v : V} (hu : u ∈ left ∪ right) (hv : v ∈ left ∪ right)
      (h : tag u = tag v) :
      (u ∈ left ∧ v ∈ left ∧ P.block u = P.block v) ∨
        (u ∈ right ∧ v ∈ right ∧ Q.block u = Q.block v) := by
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · simp only [tag, if_pos hu, if_pos hv] at h
      exact Or.inl ⟨hu, hv, by omega⟩
    · simp only [tag, if_pos hu, if_neg (notLeft hv)] at h
      omega
    · simp only [tag, if_neg (notLeft hu), if_pos hv] at h
      omega
    · simp only [tag, if_neg (notLeft hu), if_neg (notLeft hv)] at h
      exact Or.inr ⟨hu, hv, by omega⟩
  refine ⟨tag, a, b, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · simpa [a, b, hv] using P.proper v hv
    · simpa [a, b, notLeft hv] using Q.proper v hv
  · intro u hu v hv h
    rcases sameSide hu hv h with ⟨hu, hv, he⟩ | ⟨hu, hv, he⟩
    · simpa [a, b, hu, hv] using P.same u hu v hv he
    · simpa [a, b, notLeft hu, notLeft hv] using Q.same u hu v hv he
  · intro v hv
    rcases Finset.mem_union.mp hv with hp | hq
    · have sub : ((left ∪ right).filter fun u => tag u = tag v) ⊆
          (left.filter fun u => P.block u = P.block v) := by
        intro u hu
        obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
        rcases sameSide hu hv he with ⟨h, _, he⟩ | ⟨_, h, _⟩
        · exact Finset.mem_filter.mpr ⟨h, he⟩
        · exact (notLeft h hp).elim
      simpa [a, b, hp] using (Finset.card_le_card sub).trans (P.room v hp)
    · have sub : ((left ∪ right).filter fun u => tag u = tag v) ⊆
          (right.filter fun u => Q.block u = Q.block v) := by
        intro u hu
        obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
        rcases sameSide hu hv he with ⟨_, h, _⟩ | ⟨h, _, he⟩
        · exact (notLeft hq h).elim
        · exact Finset.mem_filter.mpr ⟨h, he⟩
      simpa [a, b, notLeft hq] using (Finset.card_le_card sub).trans (Q.room v hq)
  · intro u hu v hv he hn
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · have hne : P.block u ≠ P.block v := fun eq => hn (by simp [tag, hu, hv, eq])
      simpa [a, b, hu, hv] using P.forward u hu v hv he hne
    · simpa [a, b, hu, notLeft hv] using cross u hu v hv he
    · exact (closed u hu v hv he).elim
    · have hne : Q.block u ≠ Q.block v := fun eq =>
        hn (by simp [tag, notLeft hu, notLeft hv, eq])
      simpa [a, b, notLeft hu, notLeft hv] using Q.forward u hu v hv he hne

end IntervalAssignment

namespace DirectedPath

/-- Enlargement of the first axis for a digraph on `m` vertices. -/
noncomputable def intervalStretch (m : ℕ) : ℕ := ⌈512 * Real.log (2 * (m : ℝ))⌉₊

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem intervalStretch_ge {m : ℕ} (hm : 0 < m) : 32 ≤ intervalStretch m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := half_le_log_two.trans
    (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * m by linarith))
  have h := Nat.le_ceil (512 * Real.log (2 * (m : ℝ)))
  have hr : (32 : ℝ) ≤ intervalStretch m := by unfold intervalStretch; linarith
  exact_mod_cast hr

theorem intervalStretch_le {m : ℕ} (hm : 0 < m) :
    (intervalStretch m : ℝ) ≤ 514 * Real.log (2 * (m : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := half_le_log_two.trans
    (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * m by linarith))
  have h := Nat.ceil_lt_add_one (show 0 ≤ 512 * Real.log (2 * (m : ℝ)) by linarith)
  unfold intervalStretch
  linarith

private noncomputable def lossRate (A s : ℕ) : ℝ := 1 / 8 + 32 / (A : ℝ) * Real.log (s : ℝ)

private theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

private theorem lossRate_mono (A : ℕ) {s t : ℕ} (h : s ≤ t) : lossRate A s ≤ lossRate A t := by
  unfold lossRate
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hz : s = 0
  · simpa [hz] using log_nat_nonneg t
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast h)

private theorem lossRate_sub_nonneg (A s : ℕ) (ha : 32 ≤ A) :
    0 ≤ lossRate A s - 1 / (A : ℝ) := by
  have hA : (32 : ℝ) ≤ A := by exact_mod_cast ha
  have h : 1 / (A : ℝ) ≤ 1 / 8 := (div_le_iff₀ (by linarith : (0 : ℝ) < A)).mpr (by linarith)
  have hn : 0 ≤ 32 / (A : ℝ) * Real.log (s : ℝ) :=
    mul_nonneg (by positivity) (log_nat_nonneg s)
  unfold lossRate
  linarith

private theorem lossRate_shrink {A s t : ℕ} (ha : 0 < A) (ht : 0 < t)
    (h : 32 * t ≤ 31 * s) : lossRate A t ≤ lossRate A s - 1 / (A : ℝ) := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < s := by omega
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hr : (32 : ℝ) * t ≤ 31 * s := by exact_mod_cast h
  have hcut : (t : ℝ) / s ≤ 31 / 32 := (div_le_iff₀ hs').mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hs')
  rw [Real.log_div hp.ne' hs'.ne'] at hlog
  have hb : Real.log (t : ℝ) ≤ Real.log (s : ℝ) - 1 / 32 := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 32 / (A : ℝ) by positivity)
  have he : 32 / (A : ℝ) * (1 / 32) = 1 / (A : ℝ) := by ring
  unfold lossRate
  rw [mul_sub, he] at hm
  linarith

variable {V : Type*} [DecidableEq V] {E : V → V → Prop} {L : ℕ}

private theorem retain (A : ℕ) (hA : 32 ≤ A) (s : Finset V) (I : PathBudget E s L) :
    ∃ (w : Finset V) (J : IntervalAssignment E w (A * L)), w ⊆ s ∧
      ((s.card : ℝ) - w.card ≤ (s.card : ℝ) * lossRate A s.card) ∧
      ∀ v ∈ w, A * I.start v ≤ J.start v ∧ J.stop v ≤ A * I.stop v := by
  classical
  have ha : 0 < A := by omega
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have merge {left right : Finset V} (hl : left ⊂ s) (hr : right ⊂ s)
        (hd : Disjoint left right)
        (hc : ∀ u ∈ right, ∀ v ∈ left, ¬ E u v)
        (deleted : ℕ) (hsize : left.card + right.card + deleted = s.card)
        (rate : ℝ) (h0 : 0 ≤ rate) (rl : lossRate A left.card ≤ rate)
        (rr : lossRate A right.card ≤ rate)
        (cost : (deleted : ℝ) ≤ (s.card : ℝ) * (lossRate A s.card - rate)) :
        ∃ (w : Finset V) (J : IntervalAssignment E w (A * L)), w ⊆ s ∧
          ((s.card : ℝ) - w.card ≤ (s.card : ℝ) * lossRate A s.card) ∧
          ∀ v ∈ w, A * I.start v ≤ J.start v ∧ J.stop v ≤ A * I.stop v := by
      obtain ⟨IL, IR, el, er, hcross⟩ := I.split hl.subset hr.subset hd hc
      obtain ⟨wl, JL, hwl, khl, Ll⟩ := ih left hl IL
      obtain ⟨wr, JR, hwr, khr, Lr⟩ := ih right hr IR
      have hwdis : Disjoint wl wr := hd.mono hwl hwr
      let J := IntervalAssignment.join JL JR hwdis (fun u hu v hv => hc u (hwr hu) v (hwl hv))
        (fun u hu v hv h =>
          (Ll u hu).2.trans ((Nat.mul_le_mul_left A (hcross u (hwl hu) v (hwr hv) h)).trans (Lr v hv).1))
      refine ⟨wl ∪ wr, J, Finset.union_subset (hwl.trans hl.subset) (hwr.trans hr.subset), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hwdis, Nat.cast_add]
        have hs : (left.card : ℝ) + right.card + deleted = s.card := by exact_mod_cast hsize
        have ml := khl.trans (mul_le_mul_of_nonneg_left rl (by positivity))
        have mr := khr.trans (mul_le_mul_of_nonneg_left rr (by positivity))
        have addcap : (left.card : ℝ) + right.card ≤ s.card := by linarith
        have cap := mul_le_mul_of_nonneg_right addcap h0
        nlinarith only [hs, ml, mr, cost, cap]
      · intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · have bounds := Ll v hv
          have nest := el v (hwl hv)
          change A * I.start v ≤ (if v ∈ wl then JL.start v else JR.start v) ∧
            (if v ∈ wl then JL.stop v else JR.stop v) ≤ A * I.stop v
          simp only [if_pos hv]
          exact ⟨(Nat.mul_le_mul_left A nest.1).trans bounds.1,
            bounds.2.trans (Nat.mul_le_mul_left A nest.2)⟩
        · have bounds := Lr v hv
          have nest := er v (hwr hv)
          have hn : v ∉ wl := fun hm => (Finset.disjoint_left.mp hwdis) hm hv
          change A * I.start v ≤ (if v ∈ wl then JL.start v else JR.start v) ∧
            (if v ∈ wl then JL.stop v else JR.stop v) ≤ A * I.stop v
          simp only [if_neg hn]
          exact ⟨(Nat.mul_le_mul_left A nest.1).trans bounds.1,
            bounds.2.trans (Nat.mul_le_mul_left A nest.2)⟩
    rcases s.eq_empty_or_nonempty with rfl | hnonempty
    · refine ⟨∅, ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp
    obtain ⟨root, hroot, hmax⟩ := Finset.exists_max_image s I.start hnonempty
    let t := I.start root
    let d := (s.card - 1) / A + 1
    let bad := s.filter fun v => I.stop v < t + d
    have bs : bad ⊆ s := Finset.filter_subset _ _
    have sp : 0 < s.card := Finset.card_pos.mpr hnonempty
    have mod_lt := Nat.mod_lt (s.card - 1) ha
    have divmod := Nat.div_add_mod (s.card - 1) A
    have cap : s.card ≤ A * d := by dsimp [d]; rw [Nat.mul_add, mul_one]; omega
    have cap' : A * (d - 1) < s.card := by
      have he : d - 1 = (s.card - 1) / A := by simp [d]
      rw [he]
      omega
    by_cases small : 8 * bad.card ≤ s.card
    · let w := s \ bad
      have hw : w ⊆ s := Finset.sdiff_subset
      have good {v : V} (hv : v ∈ w) : t + d ≤ I.stop v := by
        have h := Finset.mem_sdiff.mp hv
        exact Nat.le_of_not_gt (fun hs => h.2 (Finset.mem_filter.mpr ⟨h.1, hs⟩))
      have hp : A * t < A * (t + d) := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_add_of_pos_right (Nat.succ_pos _)) ha
      let J : IntervalAssignment E w (A * L) :=
        ⟨fun _ => 0, fun _ => A * t, fun _ => A * (t + d),
          fun v hv => ⟨hp, Nat.mul_le_mul_left _ ((good hv).trans (I.valid v (hw hv)).2)⟩,
          fun _ _ _ _ _ => ⟨rfl, rfl⟩,
          fun _ _ => by
            simpa [Nat.mul_add] using (Finset.card_le_card hw).trans cap,
          fun _ _ _ _ _ h => (h rfl).elim⟩
      refine ⟨w, J, hw, ?_, ?_⟩
      · have hdiff : w.card + bad.card = s.card := Finset.card_sdiff_add_card_eq_card bs
        have hdiff' : (w.card : ℝ) + bad.card = s.card := by exact_mod_cast hdiff
        have hsmall : (8 : ℝ) * bad.card ≤ s.card := by exact_mod_cast small
        have hrate : 1 / 8 ≤ lossRate A s.card := by
          unfold lossRate
          have hn : 0 ≤ 32 / (A : ℝ) * Real.log (s.card : ℝ) :=
            mul_nonneg (by positivity) (log_nat_nonneg _)
          linarith
        have hh := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
        linarith
      · intro v hv
        change A * I.start v ≤ A * t ∧ A * (t + d) ≤ A * I.stop v
        exact ⟨Nat.mul_le_mul_left _ (hmax v (hw hv)), Nat.mul_le_mul_left _ (good hv)⟩
    let k := (bad.card + 1) / 2
    obtain ⟨f, u, path, hf, hu, hd, hc, hsize, hsearch⟩ :=
      rooted_cut hroot bs (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega) (E := E)
    have proper {c : Finset V} (hc : c ⊆ s) (h : c.card < s.card) : c ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hc, fun eq => h.ne (congrArg Finset.card eq)⟩
    rcases hsearch with ⟨rfl, hfpos, hupos⟩ | ⟨hp, hfirst, hinside, ⟨v, hv, hlast⟩, hkf, hku⟩
    · simp only [List.length_nil, Nat.add_zero] at hsize
      have hr : 0 ≤ lossRate A s.card :=
        (lossRate_sub_nonneg A s.card hA).trans (sub_le_self _ (by positivity))
      have huc : u.card < s.card := by omega
      have hfc : f.card < s.card := by omega
      exact merge (proper hu huc) (proper hf hfc) hd.symm hc 0
        (by omega) (lossRate A s.card) hr
        (lossRate_mono A huc.le) (lossRate_mono A hfc.le) (by simp)
    · have hvp := (Finset.mem_filter.mp hv).2
      have hfit := I.fits (show PathIn E s root v path from ⟨hp, hfirst, hlast, hinside⟩)
      change I.stop v < I.start root + d at hvp
      have hlen : path.length ≤ d - 1 := by omega
      have costN : A * path.length < s.card := (Nat.mul_le_mul_left _ hlen).trans_lt cap'
      have nonempty : 0 < path.length := by
        obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hfirst
        simp
      have big : 32 < s.card := by
        exact hA.trans_lt (((Nat.le_mul_of_pos_right A nonempty).trans_lt costN))
      have cost32 : 32 * path.length < s.card :=
        (Nat.mul_le_mul_right path.length hA).trans_lt costN
      have hf32 : s.card ≤ 32 * f.card := by dsimp [k] at hkf; omega
      have hu32 : s.card ≤ 32 * u.card := by dsimp [k] at hku; omega
      have hfpos : 0 < f.card := by omega
      have hupos : 0 < u.card := by omega
      have costR : (A : ℝ) * path.length ≤ s.card := by exact_mod_cast costN.le
      refine merge (proper hu (by omega)) (proper hf (by omega)) hd.symm hc path.length
        (by omega) (lossRate A s.card - 1 / (A : ℝ))
        (lossRate_sub_nonneg A s.card hA)
        (lossRate_shrink ha hupos (by omega)) (lossRate_shrink ha hfpos (by omega)) ?_
      rw [sub_sub_cancel, mul_one_div]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < A)).mpr (by simpa [mul_comm] using costR)

/-- At least three quarters of the vertices admit an interval assignment of
width `ceil (512 * log (2*m)) * L`. The graph may contain directed cycles. -/
theorem stretch {s : Finset V} (hs : 0 < s.card) (hL : PathBound E L) :
    ∃ (w : Finset V) (_J : IntervalAssignment E w (intervalStretch s.card * L)),
      w ⊆ s ∧ 3 * s.card ≤ 4 * w.card := by
  let A := intervalStretch s.card
  have hA := intervalStretch_ge hs
  have ha : (0 : ℝ) < A := by
    have hi : 0 < A := (by decide : 0 < 32).trans_le hA
    exact_mod_cast hi
  let I : PathBudget E s L :=
    ⟨fun _ => 0, fun _ => L, ?_, fun h => by simpa using hL _ h.path⟩
  case refine_1 =>
    intro v hv
    have h : 1 ≤ L := hL [v] (by simp [DirectedPath])
    exact ⟨h, le_rfl⟩
  obtain ⟨w, J, hw, hcost, _⟩ := retain A hA s I
  have hceil : 512 * Real.log (2 * (s.card : ℝ)) ≤ (A : ℝ) := Nat.le_ceil _
  have hlog : Real.log (s.card : ℝ) ≤ Real.log (2 * (s.card : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hs) (by linarith)
  have hquot : 32 / (A : ℝ) * Real.log (s.card : ℝ) ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ ha).mpr (by linarith)
  have hr : lossRate A s.card ≤ 1 / 4 := by unfold lossRate; linarith
  have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  refine ⟨w, J, hw, ?_⟩
  have h : (3 : ℝ) * s.card ≤ 4 * w.card := by linarith
  exact_mod_cast h

end DirectedPath
end Green88
