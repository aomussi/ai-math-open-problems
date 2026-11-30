module

public import Green88.IntervalEmbedding
public import Green88.PathBudget
public import Green88.DepthFirst

@[expose] public section

namespace Green88

open DirectedPath

namespace IntervalLayout

/-- Join assignments to disjoint earlier and later vertex sets. -/
private def join {V : Type*} [DecidableEq V] {E : V → V → Prop} {left right : Finset V}
    {d : ℕ} {Width : ℕ → ℕ → Prop} (P : IntervalLayout E left d Width)
    (Q : IntervalLayout E right d Width)
    (disj : Disjoint left right)
    (closed : ∀ u ∈ right, ∀ v ∈ left, ¬ E u v)
    (cross : ∀ u ∈ left, ∀ v ∈ right, E u v → P.stop u ≤ Q.start v) :
    IntervalLayout E (left ∪ right) d Width := by
  let tag (v : V) := if v ∈ left then 2 * P.block v else 2 * Q.block v + 1
  let a (v : V) := if v ∈ left then P.start v else Q.start v
  let b (v : V) := if v ∈ left then P.stop v else Q.stop v
  have notLeft {v : V} (h : v ∈ right) : v ∉ left := fun hl => Finset.disjoint_left.mp disj hl h
  have sameSide {u v : V} (hu : u ∈ left ∪ right) (hv : v ∈ left ∪ right)
      (h : tag u = tag v) :
      (u ∈ left ∧ v ∈ left ∧ P.block u = P.block v) ∨
        (u ∈ right ∧ v ∈ right ∧ Q.block u = Q.block v) := by
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · simp only [tag, ite_eq_left hu, ite_eq_left hv] at h
      exact Or.inl ⟨hu, hv, by omega⟩
    · simp only [tag, ite_eq_left hu, ite_eq_right (notLeft hv)] at h
      omega
    · simp only [tag, ite_eq_right (notLeft hu), ite_eq_left hv] at h
      omega
    · simp only [tag, ite_eq_right (notLeft hu), ite_eq_right (notLeft hv)] at h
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
    · have hfilter : ((left ∪ right).filter fun u => tag u = tag v) =
          (left.filter fun u => P.block u = P.block v) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hu, he⟩
          rcases sameSide hu hv he with ⟨h, _, he⟩ | ⟨_, h, _⟩
          · exact ⟨h, he⟩
          · exact (notLeft h hp).elim
        · rintro ⟨hu, he⟩
          exact ⟨Finset.mem_union_left right hu, by simp [tag, hu, hp, he]⟩
      simpa [a, b, hp, hfilter] using P.room v hp
    · have hfilter : ((left ∪ right).filter fun u => tag u = tag v) =
          (right.filter fun u => Q.block u = Q.block v) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hu, he⟩
          rcases sameSide hu hv he with ⟨_, h, _⟩ | ⟨h, _, he⟩
          · exact (notLeft hq h).elim
          · exact ⟨h, he⟩
        · rintro ⟨hu, he⟩
          exact ⟨Finset.mem_union_right left hu, by simp [tag, notLeft hu, notLeft hq, he]⟩
      simpa [a, b, notLeft hq, hfilter] using Q.room v hq
  · intro u hu v hv he hn
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · have hne : P.block u ≠ P.block v := fun eq => hn (by simp [tag, hu, hv, eq])
      simpa [a, b, hu, hv] using P.forward u hu v hv he hne
    · simpa [a, b, hu, notLeft hv] using cross u hu v hv he
    · exact (closed u hu v hv he).elim
    · have hne : Q.block u ≠ Q.block v := fun eq =>
        hn (by simp [tag, notLeft hu, notLeft hv, eq])
      simpa [a, b, notLeft hu, notLeft hv] using Q.forward u hu v hv he hne

end IntervalLayout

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
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hz : s = 0
  · simpa [hz] using log_nat_nonneg t
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast h)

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

private theorem retainIntervals {Width : ℕ → ℕ → Prop}
    (A : ℕ) (ha : 0 < A) (width : ℕ → ℕ) (rate : ℕ → ℝ)
    (wpos : ∀ s, 0 < width s)
    (room : ∀ {u s}, u ≤ s → 0 < u → Width u (A * width s))
    (base : ∀ s, 1 / 8 ≤ rate s) (mono : Monotone rate)
    (short : ∀ {s k}, 0 < k → k < width s → 32 * k < s)
    (charge : ∀ {s u k}, 0 < k → k < width s → 0 < u → 32 * u ≤ 31 * s →
      rate u + (k : ℝ) / s ≤ rate s)
    (s : Finset V) (I : PathBudget E s L) :
    ∃ (w : Finset V) (J : IntervalLayout E w (A * L) Width), w ⊆ s ∧
      ((s.card : ℝ) - w.card ≤ (s.card : ℝ) * rate s.card) ∧
      ∀ v ∈ w, A * I.start v ≤ J.start v ∧ J.stop v ≤ A * I.stop v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have merge {left right : Finset V} (hl : left ⊂ s) (hr : right ⊂ s)
        (hd : Disjoint left right)
        (hc : ∀ u ∈ right, ∀ v ∈ left, ¬ E u v)
        (deleted : ℕ) (hsize : left.card + right.card + deleted = s.card)
        (budget : ℝ) (h0 : 0 ≤ budget) (rl : rate left.card ≤ budget)
        (rr : rate right.card ≤ budget)
        (cost : (deleted : ℝ) ≤ (s.card : ℝ) * (rate s.card - budget)) :
        ∃ (w : Finset V) (J : IntervalLayout E w (A * L) Width), w ⊆ s ∧
          ((s.card : ℝ) - w.card ≤ (s.card : ℝ) * rate s.card) ∧
          ∀ v ∈ w, A * I.start v ≤ J.start v ∧ J.stop v ≤ A * I.stop v := by
      obtain ⟨IL, IR, el, er, hcross⟩ := I.split hl.subset hr.subset hd hc
      obtain ⟨wl, JL, hwl, khl, Ll⟩ := ih left hl IL
      obtain ⟨wr, JR, hwr, khr, Lr⟩ := ih right hr IR
      have hwdis : Disjoint wl wr := hd.mono hwl hwr
      let J := IntervalLayout.join JL JR hwdis (fun u hu v hv => hc u (hwr hu) v (hwl hv))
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
          simp only [ite_eq_left hv]
          exact ⟨(Nat.mul_le_mul_left A nest.1).trans bounds.1,
            bounds.2.trans (Nat.mul_le_mul_left A nest.2)⟩
        · have bounds := Lr v hv
          have nest := er v (hwr hv)
          have hn : v ∉ wl := fun hm => (Finset.disjoint_left.mp hwdis) hm hv
          change A * I.start v ≤ (if v ∈ wl then JL.start v else JR.start v) ∧
            (if v ∈ wl then JL.stop v else JR.stop v) ≤ A * I.stop v
          simp only [ite_eq_right hn]
          exact ⟨(Nat.mul_le_mul_left A nest.1).trans bounds.1,
            bounds.2.trans (Nat.mul_le_mul_left A nest.2)⟩
    rcases s.eq_empty_or_nonempty with rfl | hnonempty
    · refine ⟨∅, ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp
    obtain ⟨root, hroot, hmax⟩ := Finset.exists_max_image s I.start hnonempty
    let t := I.start root
    let d := width s.card
    let bad := s.filter fun v => I.stop v < t + d
    have bs : bad ⊆ s := Finset.filter_subset _ _
    have sp : 0 < s.card := Finset.card_pos.mpr hnonempty
    by_cases small : 8 * bad.card ≤ s.card
    · let w := s \ bad
      have hw : w ⊆ s := Finset.sdiff_subset
      have good {v : V} (hv : v ∈ w) : t + d ≤ I.stop v := by
        have h := Finset.mem_sdiff.mp hv
        exact Nat.le_of_not_gt (fun hs => h.2 (Finset.mem_filter.mpr ⟨h.1, hs⟩))
      have hp : A * t < A * (t + d) := Nat.mul_lt_mul_of_pos_left
        (Nat.lt_add_of_pos_right (wpos _)) ha
      let J : IntervalLayout E w (A * L) Width :=
        ⟨fun _ => 0, fun _ => A * t, fun _ => A * (t + d),
          fun v hv => ⟨hp, Nat.mul_le_mul_left _ ((good hv).trans (I.valid v (hw hv)).2)⟩,
          fun _ _ _ _ _ => ⟨rfl, rfl⟩,
          fun v hv => by
            simp only [Nat.mul_add, Nat.add_sub_cancel_left]
            exact room ((Finset.card_le_card (Finset.filter_subset _ _)).trans
              (Finset.card_le_card hw))
              (Finset.card_pos.mpr ⟨v, by simp [hv]⟩),
          fun _ _ _ _ _ h => (h rfl).elim⟩
      refine ⟨w, J, hw, ?_, ?_⟩
      · have hdiff : w.card + bad.card = s.card := Finset.card_sdiff_add_card_eq_card bs
        have hdiff' : (w.card : ℝ) + bad.card = s.card := by exact_mod_cast hdiff
        have hsmall : (8 : ℝ) * bad.card ≤ s.card := by exact_mod_cast small
        have hrate := base s.card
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
      have hr : 0 ≤ rate s.card := by linarith [base s.card]
      have huc : u.card < s.card := by omega
      have hfc : f.card < s.card := by omega
      exact merge (proper hu huc) (proper hf hfc) hd.symm hc 0
        (by omega) (rate s.card) hr
        (mono huc.le) (mono hfc.le) (by simp)
    · have hvp := (Finset.mem_filter.mp hv).2
      have hfit := I.fits (show PathIn E s root v path from ⟨hp, hfirst, hlast, hinside⟩)
      change I.stop v < I.start root + d at hvp
      have hlen : path.length < width s.card := by change path.length < d; omega
      have path_pos : 0 < path.length := by
        obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hfirst
        simp
      have cost32 := short path_pos hlen
      have big : 32 < s.card := by omega
      have hf32 : s.card ≤ 32 * f.card := by dsimp [k] at hkf; omega
      have hu32 : s.card ≤ 32 * u.card := by dsimp [k] at hku; omega
      have hfpos : 0 < f.card := by omega
      have hupos : 0 < u.card := by omega
      have rleft := charge path_pos hlen hupos (show 32 * u.card ≤ 31 * s.card by omega)
      have rright := charge path_pos hlen hfpos (show 32 * f.card ≤ 31 * s.card by omega)
      refine merge (proper hu (by omega)) (proper hf (by omega)) hd.symm hc path.length
        (by omega) (rate s.card - (path.length : ℝ) / s.card)
        (by linarith [base u.card]) (by linarith) (by linarith) ?_
      have sp' : (0 : ℝ) < s.card := by exact_mod_cast sp
      rw [sub_sub_cancel, mul_div_cancel₀ _ sp'.ne']

private theorem retain (A : ℕ) (hA : 32 ≤ A) (s : Finset V) (I : PathBudget E s L) :
    ∃ (w : Finset V) (J : IntervalAssignment E w (A * L)), w ⊆ s ∧
      ((s.card : ℝ) - w.card ≤ (s.card : ℝ) * lossRate A s.card) ∧
      ∀ v ∈ w, A * I.start v ≤ J.start v ∧ J.stop v ≤ A * I.stop v := by
  have ha : 0 < A := by omega
  have ha' : (0 : ℝ) < A := by exact_mod_cast ha
  let d (s : ℕ) := (s - 1) / A + 1
  have top {s : ℕ} (hs : 0 < s) : s ≤ A * d s := by
    have hmod := Nat.mod_lt (s - 1) ha
    have hdiv := Nat.div_add_mod (s - 1) A
    dsimp [d]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have stack {s k : ℕ} (hk : 0 < k) (hks : k < d s) : A * k < s := by
    have hdiv := Nat.div_add_mod (s - 1) A
    dsimp [d] at hks
    have hmul := Nat.mul_le_mul_left A (show k ≤ (s - 1) / A by omega)
    have hs : 0 < s := by
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at hks
      omega
    omega
  refine retainIntervals (Width := (· ≤ ·)) A ha d (lossRate A)
    (fun j => Nat.succ_pos _)
    (fun h hpos => h.trans (top (hpos.trans_le h))) ?_
    (fun _ _ h => lossRate_mono A h) ?_ ?_ s I
  · intro j
    unfold lossRate
    have h := mul_nonneg (show 0 ≤ 32 / (A : ℝ) by positivity) (log_nat_nonneg j)
    linarith
  · intro j k hk hkd
    exact (Nat.mul_le_mul_right k hA).trans_lt (stack hk hkd)
  · intro j u k hk hkd hu hshrink
    have hj : 0 < j := by have hh := stack hk hkd; omega
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hs : (k : ℝ) * A ≤ j := by exact_mod_cast (by simpa [Nat.mul_comm] using (stack hk hkd).le : k * A ≤ j)
    have hp : (k : ℝ) / j ≤ 1 / A := (div_le_div_iff₀ hj' ha').mpr (by simpa using hs)
    linarith [lossRate_shrink ha hu hshrink]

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

/-- The constant in the lower bound on an interval width at the original scale. -/
noncomputable def intervalWidthFactor (ε : ℝ) : ℝ :=
  min (1 / 32) (((32 / 31 : ℝ) ^ ε - 1) / 8)

theorem intervalWidthFactor_pos {ε : ℝ} (hε : 0 < ε) : 0 < intervalWidthFactor ε :=
  lt_min (by norm_num) (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 32 / 31) hε])

/-- At the original scale, block widths are bounded below by a fixed power
of the block size. The decrease of the loss budget at a balanced split
pays for its depth-first search stack. -/
theorem intervals_at_original_scale {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (s : Finset V) (hL : PathBound E L) :
    ∃ (w : Finset V) (_ : IntervalLayout E w L
        (fun u d => intervalWidthFactor ε * (u : ℝ) ^ (1 - ε) ≤ (d : ℝ))),
      w ⊆ s ∧ 3 * s.card ≤ 4 * w.card := by
  let c := intervalWidthFactor ε
  let width (j : ℕ) := ⌈c * (max 1 (j : ℝ)) ^ (1 - ε)⌉₊
  let rate (j : ℕ) := 1 / 4 - (max 1 (j : ℝ)) ^ (-ε) / 8
  have hc : 0 < c := intervalWidthFactor_pos hε
  have hc₀ : c ≤ 1 / 32 := min_le_left _ _
  have hc₁ : c ≤ ((32 / 31 : ℝ) ^ ε - 1) / 8 := min_le_right _ _
  have expon : 0 ≤ 1 - ε := by linarith
  have neg : -ε ≤ 0 := by linarith
  have bound (j : ℕ) : 1 / 8 ≤ rate j := by
    have h := Real.rpow_le_rpow_of_exponent_le (le_max_left (1 : ℝ) (j : ℝ)) neg
    rw [Real.rpow_zero] at h
    dsimp [rate]
    linarith
  have hmono : Monotone rate := by
    intro a b hab
    have he : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < max 1 (a : ℝ))
      (max_le_max_left 1 he) neg
    dsimp [rate]
    linarith
  have stack {j k : ℕ} (hk : 0 < k) (hlt : k < width j) :
      0 < j ∧ (k : ℝ) < c * (j : ℝ) ^ (1 - ε) := by
    have hr : (k : ℝ) < c * (max 1 (j : ℝ)) ^ (1 - ε) :=
      lt_of_not_ge fun h => (not_le_of_gt hlt) (Nat.ceil_le.mpr h)
    have hj : 0 < j := by
      by_contra hz
      have hj₀ : j = 0 := by omega
      have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp [hj₀] at hr
      linarith
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨hj, by simpa [max_eq_right hj₁] using hr⟩
  let I : PathBudget E s L :=
    ⟨fun _ => 0, fun _ => L, ?_, fun h => by simpa using hL _ h.path⟩
  case refine_1 =>
    intro v _
    exact ⟨hL [v] (by simp [DirectedPath]), le_rfl⟩
  have hwpos (j : ℕ) : 0 < width j := by
    have hp : 0 < c * (max 1 (j : ℝ)) ^ (1 - ε) := by positivity
    exact Nat.ceil_pos.mpr hp
  have hroom {u j : ℕ} (h : u ≤ j) :
      c * (u : ℝ) ^ (1 - ε) ≤ (1 * width j : ℕ) := by
    have huv : (u : ℝ) ≤ j := by exact_mod_cast h
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ u)
      (huv.trans (le_max_right 1 (j : ℝ))) expon
    simpa [width] using (mul_le_mul_of_nonneg_left hp hc.le).trans (Nat.le_ceil _)
  have hshort {j k : ℕ} (hk : 0 < k) (hk' : k < width j) : 32 * k < j := by
    obtain ⟨hj, hfit⟩ := stack hk hk'
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hp : (j : ℝ) ^ (1 - ε) ≤ j := by
      simpa using Real.rpow_le_rpow_of_exponent_le hj₁ (show 1 - ε ≤ 1 by linarith)
    have h : (32 : ℝ) * k < j := calc
      _ < 32 * (c * (j : ℝ) ^ (1 - ε)) := mul_lt_mul_of_pos_left hfit (by norm_num)
      _ = (32 * c) * (j : ℝ) ^ (1 - ε) := by ring
      _ ≤ 1 * (j : ℝ) ^ (1 - ε) := mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)
      _ ≤ j := by simpa using hp
    exact_mod_cast h
  have hcharge {j u k : ℕ} (hk : 0 < k) (hk' : k < width j) (hu : 0 < u)
      (hshr : 32 * u ≤ 31 * j) : rate u + (k : ℝ) / j ≤ rate j := by
    obtain ⟨hj, hfit⟩ := stack hk hk'
    have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj
    have hu₀ : (0 : ℝ) < u := by exact_mod_cast hu
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hshr' : (32 : ℝ) * u ≤ 31 * j := by exact_mod_cast hshr
    have hp := Real.rpow_le_rpow_of_nonpos hu₀
      (show (u : ℝ) ≤ (31 / 32 : ℝ) * j by linarith) neg
    rw [Real.mul_rpow (by norm_num) hj₀.le,
      show (31 / 32 : ℝ) = (32 / 31 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (32 / 31 : ℝ)),
      inv_inv] at hp
    have hdiv : (k : ℝ) / j ≤ c * (j : ℝ) ^ (-ε) := by
      apply (div_le_iff₀ hj₀).mpr
      have he : (j : ℝ) ^ (-ε) * j = (j : ℝ) ^ (1 - ε) := by
        simpa only [Real.rpow_one, show -ε + 1 = 1 - ε by ring] using
          (Real.rpow_add hj₀ (-ε) 1).symm
      simpa only [mul_assoc, he] using hfit.le
    have hcap := mul_le_mul_of_nonneg_right hc₁
      (Real.rpow_nonneg hj₀.le (-ε))
    dsimp [rate]
    rw [max_eq_right hj₁, max_eq_right hu₁]
    nlinarith only [hp, hdiv, hcap]
  obtain ⟨w, J, hw, hs, _⟩ := retainIntervals
    (Width := fun u d => c * (u : ℝ) ^ (1 - ε) ≤ (d : ℝ))
    1 (by decide) width rate hwpos (fun h _ => hroom h) bound hmono
    hshort hcharge s I
  have hr : rate s.card ≤ 1 / 4 := by
    dsimp [rate]
    have hp : 0 ≤ (max 1 (s.card : ℝ)) ^ (-ε) := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  have hcard : (3 : ℝ) * s.card ≤ 4 * w.card := by linarith only [hs.trans hmul]
  exact ⟨w, by simpa only [Nat.one_mul] using J, hw, by exact_mod_cast hcard⟩

end DirectedPath
end Green88
