module

public import Green88.ColorAvoiding

@[expose] public section

namespace Green88

open Relation DirectedPath

/-- An interval is half-open: its available integer coordinates are
`start v, ..., stop v - 1`. Vertices in a block share their interval. -/
structure IntervalLayout {V : Type*} [DecidableEq V] (E : V → V → Prop)
    (s : Finset V) (d : ℕ) (Width : ℕ → ℕ → Prop) where
  block : V → ℕ
  start : V → ℕ
  stop : V → ℕ
  proper : ∀ v ∈ s, start v < stop v ∧ stop v ≤ d
  same : ∀ u ∈ s, ∀ v ∈ s, block u = block v → start u = start v ∧ stop u = stop v
  room : ∀ v ∈ s, Width (s.filter fun u => block u = block v).card (stop v - start v)
  forward : ∀ u ∈ s, ∀ v ∈ s, E u v → block u ≠ block v → stop u ≤ start v

abbrev IntervalAssignment {V : Type*} [DecidableEq V] (E : V → V → Prop)
    (s : Finset V) (d : ℕ) := IntervalLayout E s d (· ≤ ·)

namespace IntervalAssignment

private theorem priority_acyclic {V : Type*} {P B : V → V → Prop}
    (pt : ∀ {x y z}, P x y → P y z → P x z) (pi : ∀ x, ¬ P x x)
    (hb : Acyclic B) (inc : ∀ {x y}, B x y → ¬ P x y ∧ ¬ P y x)
    (total : ∀ {x y}, x ≠ y → ¬ P x y → ¬ P y x → TransGen B x y ∨ TransGen B y x) :
    Acyclic (fun x y => TransGen B x y ∨ (P x y ∧ ¬ TransGen B y x)) := by
  let Q := TransGen B
  let R := fun x y => Q x y ∨ (P x y ∧ ¬ Q y x)
  have asym {x y} (hxy : R x y) (hyx : R y x) : False := by
    rcases hxy with hxy | ⟨hxy, hn⟩ <;> rcases hyx with hyx | ⟨hyx, hm⟩
    · exact hb _ (hxy.trans hyx)
    · exact hm hxy
    · exact hn hyx
    · exact pi _ (pt hxy hyx)
  have comparable {x y} (hne : x ≠ y) : R x y ∨ R y x := by
    by_cases hxy : Q x y
    · exact Or.inl (Or.inl hxy)
    by_cases hyx : Q y x
    · exact Or.inr (Or.inl hyx)
    by_cases h : P x y
    · exact Or.inl (Or.inr ⟨h, hyx⟩)
    by_cases h' : P y x
    · exact Or.inr (Or.inr ⟨h', hxy⟩)
    exact ((total hne h h').elim hxy hyx).elim
  have bridge {x y z} (hxy : P x y) (hyz : P y z) (hzx : Q z x)
      (hyx : ¬ Q y x) (hzy : ¬ Q z y) : False := by
    have step {w} (hw : ReflTransGen B z w) : P y w ∨ Q z y ∨ Q y w := by
      induction hw with
      | refl => exact Or.inl hyz
      | @tail u v hzu huv ih =>
        rcases ih with hyu | hzy | hyu
        · have hne : y ≠ v := fun h => (inc huv).2 (h ▸ hyu)
          have hnvy : ¬ P v y := fun hvy => (inc huv).2 (pt hvy hyu)
          by_cases hyv : P y v
          · exact Or.inl hyv
          rcases total hne hyv hnvy with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (TransGen.trans_right (hzu.tail huv) h))
        · exact Or.inr (Or.inl hzy)
        · exact Or.inr (Or.inr (hyu.tail huv))
    rcases step hzx.to_reflTransGen with h | h | h
    · exact pi _ (pt hxy h)
    · exact hzy h
    · exact hyx h
  have triangle {x y z} (xy : R x y) (yz : R y z) (zx : R z x) : False := by
    rcases xy with xy | ⟨xy, nxy⟩ <;> rcases yz with yz | ⟨yz, nyz⟩ <;>
      rcases zx with zx | ⟨zx, nzx⟩
    · exact hb _ ((xy.trans yz).trans zx)
    · exact nzx (xy.trans yz)
    · exact nyz (zx.trans xy)
    · exact bridge yz zx xy nyz nzx
    · exact nxy (yz.trans zx)
    · exact bridge zx xy yz nzx nxy
    · exact bridge xy yz zx nxy nyz
    · exact pi _ (pt (pt xy yz) zx)
  have trans {x y z} (hxy : R x y) (hyz : R y z) : R x z := by
    have hne : x ≠ z := fun he => asym hxy (he.symm ▸ hyz)
    exact (comparable hne).resolve_right (triangle hxy hyz)
  intro x hx
  have close {u v} (h : TransGen R u v) : R u v := by
    induction h with
    | single h => exact h
    | tail _ h ih => exact trans ih h
  exact asym (close hx) (close hx)

private theorem scaleKey_lt {n a b : ℕ} {i j : Fin n} (h : a < b) :
    a * n + i.val < b * n + j.val := calc
  _ < a * n + n := Nat.add_lt_add_left i.isLt _
  _ = (a + 1) * n := by rw [Nat.add_mul, one_mul]
  _ ≤ b * n := Nat.mul_le_mul_right n h
  _ ≤ _ := Nat.le_add_right _ _

/-- The two unexpanded coordinates distinguish all vertices. Across different
blocks, any first coordinates from the respective intervals give comparable triples. -/
theorem planar_labels {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    {s : Finset V} {d n₁ n₂ : ℕ} {Width : ℕ → ℕ → Prop}
    (J : IntervalLayout (T.avoid 0) s d Width)
    (h₁ : PathBound ((T.induced s).avoid 1) n₁) (h₂ : PathBound ((T.induced s).avoid 2) n₂) :
    ∃ f g : {v // v ∈ s} → ℕ,
      (∀ v, f v < n₁ ∧ g v < n₂) ∧ Function.Injective (fun v => (f v, g v)) ∧
      ∀ (u v : {v // v ∈ s}) (x y : ℕ), J.block u.val ≠ J.block v.val →
        J.start u.val ≤ x → x < J.stop u.val →
        J.start v.val ≤ y → y < J.stop v.val →
        Comparable (![x, f u, g u] : Fin 3 → ℕ) ![y, f v, g v] := by
  classical
  let W := {v // v ∈ s}
  let U := T.induced s
  let block (v : W) := J.block v.val
  let a (v : W) := J.start v.val
  let p (v : W) := J.stop v.val
  let ident := Fintype.equivFin W
  have proper (v : W) : a v < p v ∧ p v ≤ d := J.proper _ v.prop
  have same {u v : W} (h : block u = block v) : a u = a v ∧ p u = p v :=
    J.same _ u.prop _ v.prop h
  let P (u v : W) : Prop := p u ≤ a v ∨ (block u = block v ∧ ident u < ident v)
  have p_irrefl (v : W) : ¬ P v v := by
    intro h
    rcases h with h | ⟨_, h⟩
    · exact (not_le_of_gt (proper v).1) h
    · exact lt_irrefl _ h
  have p_trans {u v w : W} (h₁ : P u v) (h₂ : P v w) : P u w := by
    rcases h₁ with h | ⟨h, hi⟩ <;> rcases h₂ with h' | ⟨h', hj⟩
    · exact Or.inl (h.trans ((proper v).1.le.trans h'))
    · exact Or.inl ((same h').1 ▸ h)
    · exact Or.inl ((same h).2.symm ▸ h')
    · exact Or.inr ⟨h.trans h', hi.trans hj⟩
  have p_total_block {u v : W} (hne : u ≠ v) (h : block u = block v) :
      P u v ∨ P v u :=
    (lt_or_gt_of_ne (ident.injective.ne hne)).imp
      (fun hlt => Or.inr ⟨h, hlt⟩) (fun hlt => Or.inr ⟨h.symm, hlt⟩)
  let E (u v : W) := U.edge u v ∧ ¬ P u v ∧ ¬ P v u
  have color_zero {u v : W} (he : E u v) : U.color u v = 0 := by
    by_contra hz
    have hn : u ≠ v := fun e => U.loopless v (e ▸ he.1)
    have hblock : block u ≠ block v := fun h =>
      (p_total_block hn h).elim he.2.1 he.2.2
    exact he.2.1 (Or.inl (J.forward _ u.prop _ v.prop ⟨he.1, hz⟩ hblock))
  obtain ⟨B, _, Bsub, Bacyclic, Bmax⟩ := extend_acyclic
    (E := fun _ _ : W => False) (F := E) (fun _ _ h => h.elim)
    (fun _ h => by cases h with | single h => exact h | tail _ h => exact h)
    (fun v he => U.loopless v he.1)
  let Q := TransGen B
  have q_total {u v : W} (hne : u ≠ v) (h₁ : ¬ P u v) (h₂ : ¬ P v u) :
      Q u v ∨ Q v u := by
    rcases U.total u v hne with he | he
    · exact Bmax u v ⟨he, h₁, h₂⟩
    · exact (Bmax v u ⟨he, h₂, h₁⟩).symm
  let R (u v : W) := Q u v ∨ (P u v ∧ ¬ Q v u)
  have acR : Acyclic R :=
    priority_acyclic p_trans p_irrefl Bacyclic (fun he => (Bsub _ _ he).2) q_total
  have extend (i : Fin 3) (hi : i ≠ 0) :
      ∃ H : W → W → Prop, H ≤ U.avoid i ∧ Acyclic H ∧ B ≤ H ∧
        (∀ u v, U.avoid i u v → U.color u v ≠ 0 →
          block u ≠ block v → ¬ Q u v → ¬ Q v u → H u v) ∧
        ∀ u v, U.avoid i u v → TransGen H u v ∨ TransGen H v u := by
    let F (u v : W) := B u v ∨ (U.avoid i u v ∧ U.color u v ≠ 0 ∧
      block u ≠ block v ∧ ¬ Q u v ∧ ¬ Q v u)
    have hFR : F ≤ R := by
      rintro u v (h | ⟨he, hc, hblock, _, hq⟩)
      · exact Or.inl (TransGen.single h)
      · exact Or.inr ⟨Or.inl (J.forward _ u.prop _ v.prop ⟨he.1, hc⟩ hblock), hq⟩
    have hsub : F ≤ U.avoid i := by
      rintro u v (h | h)
      · have he := Bsub u v h
        exact ⟨he.1, fun eq => hi (eq.symm.trans (color_zero he))⟩
      · exact h.1
    obtain ⟨H, hFH, hH, hA, hMax⟩ := extend_acyclic hsub
      (fun v h => acR v (TransGen.mono hFR v v h)) (fun v h => U.loopless v h.1)
    exact ⟨H, hH, hA, fun u v h => hFH u v (Or.inl h),
      fun u v he hc hb hq hq' => hFH u v (Or.inr ⟨he, hc, hb, hq, hq'⟩), hMax⟩
  obtain ⟨H₁, sub₁, ac₁, keep₁, tie₁, max₁⟩ := extend 1 (by decide)
  obtain ⟨H₂, sub₂, ac₂, keep₂, tie₂, max₂⟩ := extend 2 (by decide)
  let f (v : W) := height H₁ v - 1
  let g (v : W) := height H₂ v - 1
  have inc {H : W → W → Prop} (h : Acyclic H) {u v : W} (huv : TransGen H u v) :
      height H u - 1 < height H v - 1 := by
    have hlt := reach_lt (fun _ _ h' => height_lt h h') huv
    have hp := height_pos H u
    omega
  have q_inc {u v : W} (h : Q u v) : f u < f v ∧ g u < g v :=
    ⟨inc ac₁ (TransGen.mono keep₁ u v h), inc ac₂ (TransGen.mono keep₂ u v h)⟩
  have f_tie {u v : W} (he : U.edge u v) (h : f u = f v) : U.color u v = 1 := by
    apply Classical.byContradiction
    intro hn
    exact (max₁ u v ⟨he, hn⟩).elim
      (fun hp => (inc ac₁ hp).ne h) (fun hp => (inc ac₁ hp).ne h.symm)
  have g_tie {u v : W} (he : U.edge u v) (h : g u = g v) : U.color u v = 2 := by
    apply Classical.byContradiction
    intro hn
    exact (max₂ u v ⟨he, hn⟩).elim
      (fun hp => (inc ac₂ hp).ne h) (fun hp => (inc ac₂ hp).ne h.symm)
  have heights (v : W) : f v < n₁ ∧ g v < n₂ := by
    have hpos₁ := height_pos H₁ v
    have hpos₂ := height_pos H₂ v
    have hcap₁ := height_le sub₁ h₁ v
    have hcap₂ := height_le sub₂ h₂ v
    dsimp [f, g]
    omega
  have fginj : Function.Injective (fun v => (f v, g v)) := by
    intro u v heq
    by_contra hne
    have impossible {u v : W} (he : U.edge u v) (hf : f u = f v) (hg : g u = g v) : False :=
      (by decide : (1 : Fin 3) ≠ 2) ((f_tie he hf).symm.trans (g_tie he hg))
    rcases U.total u v hne with he | he
    · exact impossible he (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · exact impossible he (congrArg Prod.fst heq.symm) (congrArg Prod.snd heq.symm)
  have cross {u v : W} (he : U.edge u v) (hn : u ≠ v) (x y : ℕ)
      (hblock : block u ≠ block v) (hax : a u ≤ x) (hpx : x < p u)
      (hay : a v ≤ y) (hpy : y < p v) :
      Comparable (![x, f u, g u] : Fin 3 → ℕ) ![y, f v, g v] := by
    by_cases hq : Q u v
    · exact Or.inl ⟨1, 2, by decide, (q_inc hq).1, (q_inc hq).2⟩
    by_cases hq' : Q v u
    · exact Or.inr ⟨1, 2, by decide, (q_inc hq').1, (q_inc hq').2⟩
    have sep : p u ≤ a v ∨ p v ≤ a u := by
      exact (Classical.not_not.mp (fun h => by
        have hP : ¬ P u v := fun hu => h (Or.inl (hu.resolve_right (fun h' => hblock h'.1)))
        have hP' : ¬ P v u := fun hv => h (Or.inr (hv.resolve_right (fun h' => hblock h'.1.symm)))
        exact (q_total hn hP hP').elim hq hq'))
    have nx : x ≠ y := sep.elim
      (fun h => (hpx.trans_le (h.trans hay)).ne)
      (fun h => (hpy.trans_le (h.trans hax)).ne')
    have order (hc : U.color u v ≠ 0) : x < y :=
      hpx.trans_le ((J.forward _ u.prop _ v.prop ⟨he, hc⟩ hblock).trans hay)
    apply ColoredTournament.comparable_from_sections
    · exact fun h => (nx h).elim
    · intro (h : f u = f v)
      have hc : U.color u v ≠ 0 := (f_tie he h).trans_ne (by decide)
      have hi : U.color u v ≠ 2 := (f_tie he h).trans_ne (by decide)
      have hk := tie₂ u v ⟨he, hi⟩ hc hblock hq hq'
      exact Or.inl ⟨order hc, inc ac₂ (TransGen.single hk)⟩
    · intro (h : g u = g v)
      have hc : U.color u v ≠ 0 := (g_tie he h).trans_ne (by decide)
      have hi : U.color u v ≠ 1 := (g_tie he h).trans_ne (by decide)
      have hk := tie₁ u v ⟨he, hi⟩ hc hblock hq hq'
      exact Or.inl ⟨order hc, inc ac₁ (TransGen.single hk)⟩
  refine ⟨f, g, heights, fginj, ?_⟩
  intro u v x y hn hax hpx hay hpy
  have hne : u ≠ v := fun h => hn (congrArg (fun t : W => J.block t.val) h)
  exact (U.total u v hne).elim (fun h => cross h hne x y hn hax hpx hay hpy)
    (fun h => comparable_symm (cross h hne.symm y x hn.symm hay hpy hax hpx))

/-- If the nonzero-color edges between blocks respect strictly separated
intervals, all vertices embed in a rectangle with just the first side
given by the interval assignment. -/
theorem comparable_rectangle {V : Type*} [DecidableEq V] (T : ColoredTournament V)
    {s : Finset V} {d n₁ n₂ : ℕ} (J : IntervalAssignment (T.avoid 0) s d)
    (h₁ : PathBound ((T.induced s).avoid 1) n₁) (h₂ : PathBound ((T.induced s).avoid 2) n₂) :
    ∃ S : Finset (Fin 3 → ℕ), PairwiseComparable S ∧ InRectangle ![d,n₁,n₂] S ∧
      S.card = s.card := by
  classical
  let W := {v // v ∈ s}
  let block (v : W) := J.block v.val
  let a (v : W) := J.start v.val
  let p (v : W) := J.stop v.val
  let ident := Fintype.equivFin W
  have proper (v : W) : a v < p v ∧ p v ≤ d := J.proper _ v.prop
  have same {u v : W} (h : block u = block v) : a u = a v ∧ p u = p v :=
    J.same _ u.prop _ v.prop h
  obtain ⟨f, g, heights, fginj, cross⟩ := planar_labels T J h₁ h₂
  let score (v : W) := f v + g v
  let key (v : W) := score v * Fintype.card W + (ident v).val
  have strictKey {u v : W} (h : score u < score v) : key u < key v := scaleKey_lt h
  have injKey : Function.Injective key := by
    intro u v h
    rcases lt_trichotomy (score u) (score v) with hk | hk | hk
    · exact ((strictKey hk).ne h).elim
    · have he : (ident u).val = (ident v).val := by
        change score u * _ + _ = score v * _ + _ at h
        rw [hk] at h
        exact Nat.add_left_cancel h
      exact ident.injective (Fin.ext he)
    · exact ((strictKey hk).ne h.symm).elim
  let fiber (v : W) := Finset.univ.filter fun w : W => block w = block v
  let before (v : W) := (fiber v).filter fun w => key w < key v
  let x (v : W) := a v + (before v).card
  have memFiber {u v : W} : u ∈ fiber v ↔ block u = block v := by simp [fiber]
  have fiber_card (v : W) : (fiber v).card ≤ p v - a v := by
    let e : fiber v ↪ (s.filter fun w => J.block w = J.block v.val) :=
      ⟨fun w => ⟨w.val.val, Finset.mem_filter.mpr ⟨w.val.prop, memFiber.mp w.prop⟩⟩,
        fun _ _ h => by
          have hval := congrArg
            (fun z : (s.filter fun w => J.block w = J.block v.val) => z.val) h
          exact Subtype.ext (Subtype.ext hval)⟩
    exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e e.injective :
      (fiber v).card ≤ (s.filter fun w => J.block w = J.block v.val).card).trans
        (J.room _ v.prop)
  have x_in (v : W) : a v ≤ x v ∧ x v < p v := by
    have hvc : v ∈ fiber v := memFiber.mpr rfl
    have hproper : before v ⊂ fiber v := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => by
        have h := Finset.mem_filter.mp (he.symm ▸ hvc : v ∈ before v)
        exact lt_irrefl _ h.2⟩
    have hl := Finset.card_lt_card hproper
    have hu := fiber_card v
    change a v ≤ a v + (before v).card ∧ a v + (before v).card < p v
    omega
  have x_order {u v : W} (hb : block u = block v) (h : key u < key v) : x u < x v := by
    have hproper : before u ⊂ before v := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun w hw => by
        obtain ⟨hw, hlt⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨memFiber.mpr ((memFiber.mp hw).trans hb), hlt.trans h⟩,
       fun he => by
        have hmem : u ∈ before v := Finset.mem_filter.mpr ⟨memFiber.mpr hb, h⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (he.symm ▸ hmem : u ∈ before u)).2⟩
    change a u + _ < a v + _
    rw [(same hb).1]
    exact Nat.add_lt_add_left (Finset.card_lt_card hproper) _
  let point (v : W) : Fin 3 → ℕ := ![x v, f v, g v]
  have bounds (v : W) : ∀ i, point v i < ![d,n₁,n₂] i := by
    intro i
    fin_cases i
    · exact (x_in v).2.trans_le (proper v).2
    · exact (heights v).1
    · exact (heights v).2
  have comp {u v : W} (hne : u ≠ v) : Comparable (point u) (point v) := by
    by_cases hblock : block u = block v
    · have nx : x u ≠ x v :=
        (lt_or_gt_of_ne (injKey.ne hne)).elim
          (fun h => (x_order hblock h).ne) (fun h => (x_order hblock.symm h).ne')
      apply ColoredTournament.comparable_from_sections
      · exact fun h => (nx h).elim
      · intro (h : f u = f v)
        have ng : g u ≠ g v := fun h' => hne (fginj (Prod.ext h h'))
        rcases lt_or_gt_of_ne ng with hlt | hlt
        · exact Or.inl ⟨x_order hblock (strictKey (by dsimp [score]; omega)), hlt⟩
        · exact Or.inr ⟨x_order hblock.symm (strictKey (by dsimp [score]; omega)), hlt⟩
      · intro (h : g u = g v)
        have nf : f u ≠ f v := fun h' => hne (fginj (Prod.ext h' h))
        rcases lt_or_gt_of_ne nf with hlt | hlt
        · exact Or.inl ⟨x_order hblock (strictKey (by dsimp [score]; omega)), hlt⟩
        · exact Or.inr ⟨x_order hblock.symm (strictKey (by dsimp [score]; omega)), hlt⟩
    · exact cross u v (x u) (x v) hblock (x_in u).1 (x_in u).2 (x_in v).1 (x_in v).2
  have injective : Function.Injective point := by
    intro u v h
    apply Classical.byContradiction
    intro hn
    have hc := comp hn
    rw [h] at hc
    rcases hc with ⟨i, _, _, hi, _⟩ | ⟨i, _, _, hi, _⟩ <;> exact lt_irrefl _ hi
  let emb : W ↪ (Fin 3 → ℕ) := ⟨point, injective⟩
  refine ⟨Finset.univ.map emb, ?_, ?_, by simp [W]⟩
  · intro _ hu _ hv hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv
    exact comp (fun he => hne (congrArg emb he))
  · intro _ hu i
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hu
    exact bounds u i

end IntervalAssignment
end Green88
