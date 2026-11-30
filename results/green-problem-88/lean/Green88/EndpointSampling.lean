module

public import Green88.GridExponentWitness
public import Green88.Sampling

@[expose] public section

namespace Green88
namespace EndpointSampling

open scoped BigOperators

private noncomputable def eventCard {X : Type*} [Fintype X] (P : X → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem eventCard_filter {X : Type*} [Fintype X] (P : X → Prop)
    [DecidablePred P] : eventCard P = (Finset.univ.filter P).card := by
  classical
  apply congrArg Finset.card
  ext x
  simp

private theorem event_congr {X : Type*} [Fintype X] {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q x) : eventCard P = eventCard Q :=
  congrArg eventCard (funext fun x => propext (h x))

private theorem event_product {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → Prop) (Q : Y → Prop) :
    eventCard (fun x : X × Y => P x.1 ∧ Q x.2) = eventCard P * eventCard Q := by
  classical
  simp only [eventCard, ← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]
  apply congrArg Finset.card
  ext x
  simp

/-- Count the choices with specified values at a set of indices. -/
private theorem constrained_count {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (keys : Finset I) (value : I → F) :
    eventCard (fun f : I → F => ∀ j ∈ keys, f j = value j) *
      Fintype.card F ^ keys.card = Fintype.card (I → F) := by
  classical
  let T := {f : I → F // ∀ j ∈ keys, f j = value j}
  let K := {j : I // j ∈ keysᶜ}
  let e : T ≃ (K → F) :=
    { toFun := fun f j => f.val j.val
      invFun := fun g =>
        ⟨fun j => if hj : j ∈ keys then value j else g ⟨j, Finset.mem_compl.mpr hj⟩,
          fun j hj => dite_eq_left hj⟩
      left_inv := fun f => Subtype.ext (funext fun j => by
        by_cases hj : j ∈ keys
        · simp [hj, f.prop j hj]
        · simp [hj])
      right_inv := fun g => funext fun j => dite_eq_right (Finset.mem_compl.mp j.prop) }
  have he : eventCard (fun f : I → F => ∀ j ∈ keys, f j = value j) = Fintype.card T := by
    rw [Fintype.card_subtype]
    exact eventCard_filter _
  rw [he, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, ← pow_add]
  rw [add_comm, Finset.card_add_card_compl]

/-- If there are w candidate events of density 1/w and distinct pairs have
density at most 1/w², at least half of all choices hit a candidate. -/
private theorem many_candidates {I X : Type*} [Fintype X] (candidates : Finset I)
    (P : I → X → Prop) {w : ℕ} (hw : 0 < w) (hcard : w ≤ candidates.card)
    (h1 : ∀ i ∈ candidates, eventCard (P i) * w = Fintype.card X)
    (h2 : ∀ i ∈ candidates, ∀ j ∈ candidates, i ≠ j →
      eventCard (fun x => P i x ∧ P j x) * w ^ 2 ≤ Fintype.card X) :
    (Fintype.card X : ℝ) ≤ 2 * (eventCard (fun x => ∃ i ∈ candidates, P i x) : ℝ) := by
  classical
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hcard
  let U : Finset X := Finset.univ
  let pairs := s.offDiag
  let hits (x : X) := s.filter fun i => P i x
  let both (z : I × I) (x : X) := P z.1 x ∧ P z.2 x
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hsum1 : (∑ i ∈ s, (eventCard (P i) : ℝ)) = Fintype.card X := by
    calc
      _ = ∑ _i ∈ s, (Fintype.card X : ℝ) / w := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (eq_div_iff hw'.ne').mpr (by exact_mod_cast h1 i (hs hi))
      _ = _ := by simp [hc]; field_simp
  have hsum2 : (∑ z ∈ pairs, (eventCard (both z) : ℝ)) ≤ Fintype.card X := by
    have hp : (pairs.card : ℝ) ≤ (w : ℝ) ^ 2 := by
      exact_mod_cast (show pairs.card ≤ w ^ 2 from by
        rw [show pairs = s.offDiag by rfl, Finset.offDiag_card, hc, pow_two]
        exact Nat.sub_le _ _)
    have hW : 0 < (w : ℝ) ^ 2 := by positivity
    calc
      _ ≤ ∑ _z ∈ pairs, (Fintype.card X : ℝ) / (w : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hz
        exact (le_div_iff₀ hW).mpr (by exact_mod_cast h2 _ (hs hi) _ (hs hj) hne)
      _ = (pairs.card : ℝ) * ((Fintype.card X : ℝ) / (w : ℝ) ^ 2) := by simp
      _ ≤ (w : ℝ) ^ 2 * ((Fintype.card X : ℝ) / (w : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by field_simp
  have hpoint (x : X) : 2 * ((hits x).card : ℝ) ≤
      2 * (if ∃ i ∈ s, P i x then (1 : ℝ) else 0) +
        ((pairs.filter fun z => both z x).card : ℝ) := by
    have hoff : (pairs.filter fun z => both z x) = (hits x).offDiag := by
      ext z
      simp only [pairs, hits, both, Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [hoff, Finset.offDiag_card]
    by_cases h : ∃ i ∈ s, P i x
    · have ha : 0 < (hits x).card := by
        obtain ⟨i, hi, hpi⟩ := h
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
      have hm : (hits x).card ≤ (hits x).card * (hits x).card :=
        Nat.le_mul_of_pos_right _ ha
      rw [ite_eq_left h, Nat.cast_sub hm, Nat.cast_mul]
      by_cases hsmall : (hits x).card = 1
      · simp [hsmall]
      have hb : (2 : ℝ) ≤ (hits x).card := by exact_mod_cast (show 2 ≤ (hits x).card by omega)
      nlinarith only [mul_nonneg (show 0 ≤ (hits x).card - (1 : ℝ) by linarith)
        (show 0 ≤ (hits x).card - (2 : ℝ) by linarith)]
    · have he : hits x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      simp [h, he]
  have t1 : ∑ x ∈ U, ((hits x).card : ℝ) = Fintype.card X := by
    simpa only [hits, eventCard, U] using (sum_filter_card_comm s U P).symm.trans hsum1
  have t2 : (∑ x ∈ U, ((pairs.filter fun z => both z x).card : ℝ)) ≤ Fintype.card X := by
    rw [← sum_filter_card_comm pairs U both]
    simpa only [eventCard_filter, U] using hsum2
  have ind : (∑ x ∈ U, if ∃ i ∈ s, P i x then (1 : ℝ) else 0) =
      (eventCard (fun x => ∃ i ∈ s, P i x) : ℝ) := by
    rw [← Finset.sum_filter]
    simp [eventCard_filter, U]
  have total := Finset.sum_le_sum (s := U) (fun x _ => hpoint x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, t1, ind] at total
  have sub : (U.filter fun x => ∃ i ∈ s, P i x) ⊆
      (U.filter fun x => ∃ i ∈ candidates, P i x) := by
    intro x hx
    obtain ⟨hU, i, hi, hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hU, i, hs hi, hp⟩
  have hm : (eventCard (fun x => ∃ i ∈ s, P i x) : ℝ) ≤
      eventCard (fun x => ∃ i ∈ candidates, P i x) := by
    simp only [eventCard_filter]
    exact_mod_cast Finset.card_le_card sub
  linarith only [total, t2, hm]

/-- Choose one offset independently in each consecutive coordinate interval. -/
private abbrev AxisSample (n w : ℕ) := Fin (n / w + 1) → Fin w

private def selected {n w : ℕ} (f : AxisSample n w) (x : ℕ) : Prop :=
  ∃ i : Fin (n / w + 1), i.val = x / w ∧ (f i).val = x % w

private def bin {n w x : ℕ} (hx : x < n) : Fin (n / w + 1) :=
  ⟨x / w, Nat.lt_succ_of_le (Nat.div_le_div_right hx.le)⟩

private def offset (x : ℕ) {w : ℕ} (hw : 0 < w) : Fin w :=
  ⟨x % w, Nat.mod_lt _ hw⟩

private theorem selected_iff {n w x : ℕ} (hx : x < n) (hw : 0 < w) (f : AxisSample n w) :
    selected f x ↔ f (bin (w := w) hx) = offset x hw := by
  constructor
  · rintro ⟨i, h, ho⟩
    have hi : i = bin (w := w) hx := Fin.ext h
    subst i
    exact Fin.ext ho
  · intro h
    exact ⟨bin hx, rfl, congrArg Fin.val h⟩

private theorem selected_count {n w x : ℕ} (hx : x < n) (hw : 0 < w) :
    eventCard (fun f : AxisSample n w => selected f x) * w =
      Fintype.card (AxisSample n w) := by
  classical
  have h := constrained_count {bin (w := w) hx} (fun _ => offset x hw)
  rw [event_congr (fun f => selected_iff hx hw f)]
  simpa using h

private theorem selected_pair_count {n w x y : ℕ} (hw : 0 < w) (hx : x < n)
    (hy : y < n) (hxy : 1 < w → x ≠ y) :
    eventCard (fun f : AxisSample n w => selected f x ∧ selected f y) * w ^ 2 ≤
      Fintype.card (AxisSample n w) := by
  classical
  by_cases h : x = y
  · subst y
    have hw' : w = 1 := by by_contra hn; exact hxy (by omega) rfl
    subst w
    simpa only [and_self, one_pow, mul_one] using (selected_count hx (by decide : 0 < 1)).le
  let ix := bin (w := w) hx
  let iy := bin (w := w) hy
  let rx := offset x hw
  let ry := offset y hw
  by_cases he : ix = iy
  · have hor : rx ≠ ry := by
      intro ho
      have hi : x / w = y / w := congrArg Fin.val he
      have hj : x % w = y % w := congrArg Fin.val ho
      apply h
      rw [← Nat.mod_add_div x w, ← Nat.mod_add_div y w, hi, hj]
    have hz : eventCard (fun f : AxisSample n w => selected f x ∧ selected f y) =
        eventCard (fun _ : AxisSample n w => False) := by
      apply event_congr
      intro f
      rw [selected_iff hx hw, selected_iff hy hw]
      change (f ix = rx ∧ f iy = ry) ↔ False
      refine ⟨fun hh => hor (hh.1.symm.trans ?_), False.elim⟩
      rw [he]
      exact hh.2
    rw [hz]
    simp [eventCard_filter]
  let value (i : Fin (n / w + 1)) := if i = ix then rx else ry
  have eq : eventCard (fun f : AxisSample n w => selected f x ∧ selected f y) =
      eventCard (fun f : AxisSample n w =>
        ∀ i ∈ ({ix,iy} : Finset (Fin (n / w + 1))), f i = value i) := by
    apply event_congr
    intro f
    simp only [selected_iff hx hw, selected_iff hy hw, Finset.mem_insert, Finset.mem_singleton]
    change (f ix = rx ∧ f iy = ry) ↔ ∀ i, i = ix ∨ i = iy → f i = value i
    constructor
    · rintro h' i (rfl | rfl)
      · simpa [value] using h'.1
      · simpa [value, Ne.symm he] using h'.2
    · intro hh
      exact ⟨by simpa [value] using hh ix (Or.inl rfl),
        by simpa [value, Ne.symm he] using hh iy (Or.inr rfl)⟩
  have count := constrained_count {ix,iy} value
  rw [eq]
  simpa [Finset.card_pair he] using count.le

private theorem selected_order {n w : ℕ} {x y : ℕ} {f : AxisSample n w}
    (hw : 0 < w) (hx : x < n) (hy : y < n) (px : selected f x) (py : selected f y)
    (h : x < y) : x / w < y / w := by
  apply lt_of_le_of_ne (Nat.div_le_div_right h.le)
  intro he
  have hi : bin (w := w) hx = bin (w := w) hy := Fin.ext he
  have ho : offset x hw = offset y hw := by
    have p := (selected_iff hx hw f).mp px
    have q := (selected_iff hy hw f).mp py
    rw [hi] at p
    exact p.symm.trans q
  have hh : x % w = y % w := congrArg Fin.val ho
  have heq : x = y := by rw [← Nat.mod_add_div x w, ← Nat.mod_add_div y w, he, hh]
  exact h.ne heq

private def planarSelected {n₁ n₂ w₁ w₂ : ℕ}
    (f : AxisSample n₁ w₁ × AxisSample n₂ w₂) (p : ℕ × ℕ) : Prop :=
  selected f.1 p.1 ∧ selected f.2 p.2

private theorem planar_count {n₁ n₂ w₁ w₂ : ℕ} {p : ℕ × ℕ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hp₁ : p.1 < n₁) (hp₂ : p.2 < n₂) :
    eventCard (fun f : AxisSample n₁ w₁ × AxisSample n₂ w₂ => planarSelected f p) * (w₁ * w₂) =
      Fintype.card (AxisSample n₁ w₁ × AxisSample n₂ w₂) := by
  unfold planarSelected
  rw [event_product (fun f : AxisSample n₁ w₁ => selected f p.1)
    (fun f : AxisSample n₂ w₂ => selected f p.2),
    mul_mul_mul_comm, selected_count hp₁ hw₁, selected_count hp₂ hw₂,
    Fintype.card_prod]

private theorem planar_pair_count {n₁ n₂ w₁ w₂ : ℕ} {p q : ℕ × ℕ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hp₁ : p.1 < n₁) (hp₂ : p.2 < n₂)
    (hq₁ : q.1 < n₁) (hq₂ : q.2 < n₂)
    (hne₁ : 1 < w₁ → p.1 ≠ q.1) (hne₂ : 1 < w₂ → p.2 ≠ q.2) :
    eventCard (fun f : AxisSample n₁ w₁ × AxisSample n₂ w₂ =>
      planarSelected f p ∧ planarSelected f q) * (w₁ * w₂) ^ 2 ≤
      Fintype.card (AxisSample n₁ w₁ × AxisSample n₂ w₂) := by
  rw [event_congr (Q := fun (f : AxisSample n₁ w₁ × AxisSample n₂ w₂) =>
    (selected f.1 p.1 ∧ selected f.1 q.1) ∧
      (selected f.2 p.2 ∧ selected f.2 q.2)) (by intro f; unfold planarSelected; tauto),
    event_product (fun f : AxisSample n₁ w₁ => selected f p.1 ∧ selected f q.1)
      (fun f : AxisSample n₂ w₂ => selected f p.2 ∧ selected f q.2),
    mul_pow, mul_mul_mul_comm, Fintype.card_prod]
  exact Nat.mul_le_mul (selected_pair_count hw₁ hp₁ hq₁ hne₁)
    (selected_pair_count hw₂ hp₂ hq₂ hne₂)

/-- Count cross-comparable Cartesian sets using independent bucket samples.
The planar candidates are a matching on the axes where sampling discards
values. An axis with bucket width one keeps every value. -/
theorem family_bound {I : Type*} (s : Finset I) {r w : Fin 3 → ℕ}
    (hw : ∀ i, 0 < w i) (X : I → Finset ℕ) (Y : I → Finset (ℕ × ℕ))
    (xb : ∀ i ∈ s, ∀ x ∈ X i, x < r 0)
    (yb : ∀ i ∈ s, ∀ y ∈ Y i, y.1 < r 1 ∧ y.2 < r 2)
    (xd : ∀ i ∈ s, w 0 ≤ (X i).card)
    (yd : ∀ i ∈ s, w 1 * w 2 ≤ (Y i).card)
    (distinct : ∀ i ∈ s, ∀ a ∈ Y i, ∀ b ∈ Y i, a ≠ b →
      (1 < w 1 → a.1 ≠ b.1) ∧ (1 < w 2 → a.2 ≠ b.2))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ X i, ∀ u ∈ Y i,
      ∀ y ∈ X j, ∀ v ∈ Y j,
      Comparable (![x, u.1, u.2] : Fin 3 → ℕ) ![y, v.1, v.2]) :
    (s.card : ℝ) ≤ 32 * ((volume r : ℝ) / volume w) ^ (gridExponent / 3) := by
  classical
  let S₀ := AxisSample (r 0) (w 0)
  let S₁ := AxisSample (r 1) (w 1)
  let S₂ := AxisSample (r 2) (w 2)
  let S := S₀ × (S₁ × S₂)
  let R (i : Fin 3) := r i / w i + 1
  let marked (i : I) (t : S) := (∃ x ∈ X i, selected t.1 x) ∧
    (∃ y ∈ Y i, planarSelected t.2 y)
  have density (i : I) (hi : i ∈ s) :
      (Fintype.card S : ℝ) ≤ 4 * (eventCard (marked i) : ℝ) := by
    let P (t : S₀) := ∃ x ∈ X i, selected t x
    let Q (t : S₁ × S₂) := ∃ y ∈ Y i, planarSelected t y
    have h0 : (Fintype.card S₀ : ℝ) ≤ 2 * (eventCard P : ℝ) :=
      many_candidates (X i) _ (hw 0) (xd i hi)
        (fun x hx => selected_count (xb i hi x hx) (hw 0))
        (fun x hx y hy hne => selected_pair_count (hw 0) (xb i hi x hx) (xb i hi y hy)
          (fun _ => hne))
    have h12 : (Fintype.card (S₁ × S₂) : ℝ) ≤ 2 * (eventCard Q : ℝ) :=
      many_candidates (Y i) _ (Nat.mul_pos (hw 1) (hw 2)) (yd i hi)
        (fun y hy => planar_count (hw 1) (hw 2) (yb i hi y hy).1 (yb i hi y hy).2)
        (fun x hx y hy hn => planar_pair_count (hw 1) (hw 2) (yb i hi x hx).1
          (yb i hi x hx).2 (yb i hi y hy).1 (yb i hi y hy).2
          (distinct i hi x hx y hy hn).1 (distinct i hi x hx y hy hn).2)
    change (Fintype.card (S₀ × (S₁ × S₂)) : ℝ) ≤
      4 * (eventCard (fun t : S₀ × (S₁ × S₂) => P t.1 ∧ Q t.2) : ℝ)
    rw [Fintype.card_prod, event_product P Q, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (2 * (eventCard P : ℝ)) * (2 * (eventCard Q : ℝ)) :=
        mul_le_mul h0 h12 (by positivity) (by positivity)
      _ = _ := by ring
  have mark_bound (t : S) : (s.filter fun i => marked i t).card ≤ boxMaximum R := by
    let A := {i // i ∈ s.filter fun i => marked i t}
    have belongs (i : A) : i.val ∈ s := (Finset.mem_filter.mp i.prop).1
    have certificates (i : A) : ∃ (x : ℕ) (y : ℕ × ℕ),
        x ∈ X i.val ∧ y ∈ Y i.val ∧ selected t.1 x ∧ planarSelected t.2 y := by
      obtain ⟨⟨x, hx, hp⟩, y, hy, hq⟩ := (Finset.mem_filter.mp i.prop).2
      exact ⟨x, y, hx, hy, hp, hq⟩
    choose x y hx hy hsx hsy using certificates
    let original (i : A) : Fin 3 → ℕ := ![x i, (y i).1, (y i).2]
    let point (i : A) (j : Fin 3) := original i j / w j
    have orig_bound (i : A) (j : Fin 3) : original i j < r j := by
      fin_cases j
      · exact xb i.val (belongs i) _ (hx i)
      · exact (yb i.val (belongs i) _ (hy i)).1
      · exact (yb i.val (belongs i) _ (hy i)).2
    have axis_order (i j : A) (k : Fin 3) (hlt : original i k < original j k) :
        point i k < point j k := by
      fin_cases k
      · exact selected_order (hw 0) (orig_bound i 0) (orig_bound j 0) (hsx i) (hsx j) hlt
      · exact selected_order (hw 1) (orig_bound i 1) (orig_bound j 1) (hsy i).1 (hsy j).1 hlt
      · exact selected_order (hw 2) (orig_bound i 2) (orig_bound j 2) (hsy i).2 (hsy j).2 hlt
    have comp {i j : A} (hn : i ≠ j) : Comparable (point i) (point j) := by
      have h := cross i.val (belongs i) j.val (belongs j)
        (fun h => hn (Subtype.ext h)) _ (hx i) _ (hy i) _ (hx j) _ (hy j)
      rcases h with ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩
      · exact Or.inl ⟨a, b, hab, axis_order i j a ha, axis_order i j b hb⟩
      · exact Or.inr ⟨a, b, hab, axis_order j i a ha, axis_order j i b hb⟩
    have pinj : Function.Injective point := by
      intro i j he
      by_contra hn
      have h := comp hn
      rw [he] at h
      rcases h with ⟨a, _, _, ha, _⟩ | ⟨a, _, _, ha, _⟩ <;> exact lt_irrefl _ ha
    let B := (Finset.univ : Finset A).map ⟨point, pinj⟩
    refine le_boxMaximum ⟨B, ?_, ?_, by simp [B, A]⟩
    · intro a ha b hb hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
      exact comp (fun h => hn (congrArg _ h))
    · intro a ha k
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (orig_bound i k).le)
  have Npos : (0 : ℝ) < Fintype.card S := by
    have h : 0 < Fintype.card S := Fintype.card_pos_iff.mpr
      ⟨fun _ => ⟨0, hw 0⟩, fun _ => ⟨0, hw 1⟩, fun _ => ⟨0, hw 2⟩⟩
    exact_mod_cast h
  have avg : (∑ i ∈ s, (eventCard (marked i) : ℝ)) ≤
      (Fintype.card S : ℝ) * boxMaximum R := by
    simp only [eventCard_filter]
    rw [sum_filter_card_comm s (Finset.univ : Finset S) marked]
    calc
      _ ≤ ∑ _t : S, (boxMaximum R : ℝ) :=
        Finset.sum_le_sum (fun t _ => by exact_mod_cast mark_bound t)
      _ = _ := by simp
  have total : (s.card : ℝ) * Fintype.card S ≤ 4 * ((Fintype.card S : ℝ) * boxMaximum R) := by
    calc
      _ = ∑ _i ∈ s, (Fintype.card S : ℝ) := by simp
      _ ≤ ∑ i ∈ s, 4 * (eventCard (marked i) : ℝ) :=
        Finset.sum_le_sum (fun i hi => density i hi)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left avg (by norm_num)
  have hs := (mul_le_mul_iff_of_pos_right Npos).mp
    (show (s.card : ℝ) * Fintype.card S ≤
        (4 * (boxMaximum R : ℝ)) * Fintype.card S by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using total)
  have hc : (s.card : ℝ) ≤ 4 * (volume R : ℝ) ^ (gridExponent / 3) :=
    hs.trans (mul_le_mul_of_nonneg_left (boxMaximum_le_optimal_power R) (by norm_num))
  rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have yw : 0 < (Y i).card := (Nat.mul_pos (hw 1) (hw 2)).trans_le (yd i hi)
  have hx : w 0 ≤ r 0 :=
    (xd i hi).trans (by
      simpa using Finset.card_le_card
        (show X i ⊆ Finset.range (r 0) from fun x hx => Finset.mem_range.mpr (xb i hi x hx)))
  have proj {a cap : ℕ} (ha : 0 < a) (f : ℕ × ℕ → ℕ) (hf : ∀ y ∈ Y i, f y < cap)
      (hu : a ≤ (Y i).card)
      (hd : 1 < a → ∀ x ∈ Y i, ∀ y ∈ Y i, x ≠ y → f x ≠ f y) : a ≤ cap := by
    by_cases ha' : 1 < a
    · have hh : ((Y i).image f).card = (Y i).card := by
        apply Finset.card_image_of_injOn
        intro x hxx y hyy he
        by_contra hne
        exact hd ha' x hxx y hyy hne he
      rw [← hh] at hu
      apply hu.trans
      have hsub : (Y i).image f ⊆ Finset.range cap := by
        intro z hz
        obtain ⟨x, hxi, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_range.mpr (hf x hxi)
      simpa using Finset.card_le_card hsub
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp yw
      have hcap := hf y hy
      omega
  have hy₁ : w 1 ≤ r 1 := proj (hw 1) Prod.fst (fun y hy => (yb i hi y hy).1)
    ((Nat.le_mul_of_pos_right _ (hw 2)).trans (yd i hi))
    (fun hh x hxx y hyy hn => (distinct i hi x hxx y hyy hn).1 hh)
  have hy₂ : w 2 ≤ r 2 := proj (hw 2) Prod.snd (fun y hy => (yb i hi y hy).2)
    ((Nat.le_mul_of_pos_left _ (hw 1)).trans (yd i hi))
    (fun hh x hxx y hyy hn => (distinct i hi x hxx y hyy hn).2 hh)
  have fits (j : Fin 3) : w j ≤ r j := by
    fin_cases j
    · exact hx
    · exact hy₁
    · exact hy₂
  have bucket_bound (j : Fin 3) : (R j : ℝ) ≤ (2 * (r j : ℝ)) / (w j : ℝ) := by
    have hh : (0 : ℝ) < w j := by exact_mod_cast hw j
    apply (le_div_iff₀ hh).mpr
    have hdiv : ((r j / w j : ℕ) : ℝ) * (w j : ℝ) ≤ r j := by
      exact_mod_cast Nat.div_mul_le_self (r j) (w j)
    have hf : (w j : ℝ) ≤ r j := by exact_mod_cast fits j
    unfold R
    push_cast
    linarith [show (((r j / w j : ℕ) : ℝ) + 1) * w j =
      ((r j / w j : ℕ) : ℝ) * w j + w j by ring]
  have vol : (volume R : ℝ) ≤ 8 * ((volume r : ℝ) / volume w) := by
    change ((∏ j, R j : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ j : Fin 3, 2 * ((r j : ℝ) / w j) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
          simpa only [mul_div_assoc] using bucket_bound j)
      _ = _ := by norm_num [Finset.prod_mul_distrib, Finset.prod_div_distrib, volume, Nat.cast_prod]
  have θpos : 0 ≤ gridExponent / 3 := by linarith [one_le_gridExponent]
  have h8 : (8 : ℝ) ^ (gridExponent / 3) ≤ 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
      (show gridExponent / 3 ≤ 1 by linarith [gridExponent_lt_two])
  calc
    _ ≤ 4 * (volume R : ℝ) ^ (gridExponent / 3) := hc
    _ ≤ 4 * (8 * ((volume r : ℝ) / volume w)) ^ (gridExponent / 3) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) vol θpos) (by norm_num)
    _ = 4 * ((8 : ℝ) ^ (gridExponent / 3) *
        ((volume r : ℝ) / volume w) ^ (gridExponent / 3)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ 4 * (8 * ((volume r : ℝ) / volume w) ^ (gridExponent / 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by positivity)) (by norm_num)
    _ = _ := by ring

end EndpointSampling
end Green88
