module

public import Green88.EndpointSampling
public import Green88.EndpointRows

@[expose] public section

namespace Green88
namespace EndpointPacking

open scoped BigOperators

/-- Blocks with a common first-coordinate interval and an injectively labelled
set of planar positions. Points in distinct blocks compare for any choice
of their first coordinates in the intervals. -/
structure Blocks (I : Type*) (r : Fin 3 → ℕ) where
  start : I → ℕ
  width : I → ℕ
  plane : I → Finset (ℕ × ℕ)
  width_pos : ∀ i, 0 < width i
  fit : ∀ i, start i + width i ≤ r 0
  planar_fit : ∀ i, ∀ y ∈ plane i, y.1 < r 1 ∧ y.2 < r 2
  cross : ∀ i j, i ≠ j → ∀ (x y : ℕ) (u v : ℕ × ℕ),
    start i ≤ x → x < start i + width i → u ∈ plane i →
    start j ≤ y → y < start j + width j → v ∈ plane j →
    Comparable (![x,u.1,u.2] : Fin 3 → ℕ) ![y,v.1,v.2]

private def Blocks.coords {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (i : I) :=
  Finset.Ico (B.start i) (B.start i + B.width i)

private theorem coords_card {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (i : I) :
    (B.coords i).card = B.width i := by simp [Blocks.coords]

private theorem swap_pair_comparable {x y : ℕ} {p q : ℕ × ℕ}
    (h : Comparable (![x,p.1,p.2] : Fin 3 → ℕ) ![y,q.1,q.2]) :
    Comparable (![x,p.2,p.1] : Fin 3 → ℕ) ![y,q.2,q.1] := by
  let e := Equiv.swap (1 : Fin 3) 2
  have eq (x : ℕ) (p : ℕ × ℕ) :
      (![x,p.2,p.1] : Fin 3 → ℕ) = fun i => (![x,p.1,p.2] : Fin 3 → ℕ) (e i) := by
    funext i
    fin_cases i <;> rfl
  rw [eq, eq]
  rcases h with ⟨a,b,hn,ha,hb⟩ | ⟨a,b,hn,ha,hb⟩
  · exact Or.inl ⟨e.symm a,e.symm b,e.symm.injective.ne hn,by simpa,by simpa⟩
  · exact Or.inr ⟨e.symm a,e.symm b,e.symm.injective.ne hn,by simpa,by simpa⟩

private def Blocks.swap {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) :
    Blocks I ![r 0,r 2,r 1] where
  start := B.start
  width := B.width
  plane := fun i => (B.plane i).image Prod.swap
  width_pos := B.width_pos
  fit := B.fit
  planar_fit := by
    intro i _ hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact (B.planar_fit i u hu).symm
  cross := by
    intro i j hn x y _ _ hxi hxx hu hyj hyy hv
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hv
    exact swap_pair_comparable (B.cross i j hn x y u v hxi hxx hu' hyj hyy hv')

private theorem matching_blocks {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (s : Finset I)
    {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (hb : ∀ i ∈ s, d ≤ B.width i)
    (hm : ∀ i ∈ s, ∃ m ⊆ B.plane i, p * p ≤ m.card ∧ EndpointRows.Matching m) :
    (s.card : ℝ) ≤ 32 * ((volume r : ℝ) / ((d : ℝ) * p * p)) ^ (gridExponent / 3) := by
  classical
  let m (i : I) := if hi : i ∈ s then (hm i hi).choose else ∅
  have props (i : I) (hi : i ∈ s) :
      m i ⊆ B.plane i ∧ p * p ≤ (m i).card ∧ EndpointRows.Matching (m i) := by
    simpa [m, hi] using (hm i hi).choose_spec
  have result := EndpointSampling.family_bound s (r := r) (w := ![d,p,p])
    (fun j => by fin_cases j <;> assumption)
    B.coords m
    (fun i _ x hx => (Finset.mem_Ico.mp hx).2.trans_le (B.fit i))
    (fun i hi y hy => B.planar_fit i y ((props i hi).1 hy))
    (fun i hi => by simpa [coords_card] using hb i hi)
    (fun i hi => (props i hi).2.1)
    (fun i hi x hx y hy hn => ⟨fun _ h => hn ((props i hi).2.2.1 hx hy h),
      fun _ h => hn ((props i hi).2.2.2 hx hy h)⟩)
    (fun i hi j hj hn x hx u hu y hy v hv =>
      B.cross i j hn x y u v (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
        ((props i hi).1 hu) (Finset.mem_Ico.mp hy).1 (Finset.mem_Ico.mp hy).2 ((props j hj).1 hv))
  simpa [volume, Fin.prod_univ_three] using result

private theorem rows_count {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (s : Finset I)
    {k t : ℕ} (hk : 0 < k) (ht : 0 < t) (u : I → Finset (ℕ × ℕ))
    (R : ∀ i, EndpointRows.RowChunks (u i) k)
    (sub : ∀ i ∈ s, u i ⊆ B.plane i)
    (budget : ∀ i ∈ s, t * (R i).count ≤ B.width i) :
    (∑ i ∈ s, ((R i).count : ℝ)) ≤
      32 * ((volume r : ℝ) / ((t : ℝ) * k)) ^ (gridExponent / 3) := by
  classical
  let A := Σ i : I, Fin (R i).count
  let S : Finset A := s.sigma fun _ => Finset.univ
  let X (a : A) := Finset.Ico (B.start a.1 + t * a.2.val)
    (B.start a.1 + t * (a.2.val + 1))
  let emb (a : A) : ℕ ↪ ℕ × ℕ := ⟨fun z => ((R a.1).row a.2,z), by
    intro x y h
    exact congrArg Prod.snd h⟩
  let Y (a : A) := ((R a.1).columns a.2).map (emb a)
  have source (a : A) (ha : a ∈ S) : a.1 ∈ s := (Finset.mem_sigma.mp ha).1
  have xbounds (a : A) (ha : a ∈ S) {x : ℕ} (hx : x ∈ X a) :
      B.start a.1 ≤ x ∧ x < B.start a.1 + B.width a.1 := by
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hx
    have h := (Nat.mul_le_mul_left t (Nat.succ_le_of_lt a.2.isLt)).trans (budget _ (source _ ha))
    exact ⟨by omega, hi.trans_le (Nat.add_le_add_left h _)⟩
  have ybounds (a : A) (ha : a ∈ S) {y : ℕ × ℕ} (hy : y ∈ Y a) : y ∈ B.plane a.1 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact sub a.1 (source a ha) ((R a.1).belongs a.2 z hz)
  have sameBlock (i : I) (a b : Fin (R i).count) (hab : a < b)
      (x y : ℕ) (p q : ℕ × ℕ) (hx : x ∈ X ⟨i,a⟩) (hy : y ∈ X ⟨i,b⟩)
      (hp : p ∈ Y ⟨i,a⟩) (hq : q ∈ Y ⟨i,b⟩) :
      TwoLess (![x,p.1,p.2] : Fin 3 → ℕ) ![y,q.1,q.2] := by
    obtain ⟨_,hx'⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy',_⟩ := Finset.mem_Ico.mp hy
    have h := Nat.mul_le_mul_left t (Nat.succ_le_of_lt (show a.val < b.val from hab))
    have first : x < y := hx'.trans_le ((Nat.add_le_add_left h _).trans hy')
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨z',hz',rfl⟩ := Finset.mem_map.mp hq
    rcases (R i).ordered a b hab with hrow | ⟨_,hcol⟩
    · exact ⟨0,1,by decide,first,hrow⟩
    · exact ⟨0,2,by decide,first,hcol z hz z' hz'⟩
  have across (a b : A) (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b)
      (x y : ℕ) (p q : ℕ × ℕ) (hx : x ∈ X a) (hy : y ∈ X b)
      (hp : p ∈ Y a) (hq : q ∈ Y b) : Comparable (![x,p.1,p.2] : Fin 3 → ℕ) ![y,q.1,q.2] := by
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    by_cases h : i = j
    · subst j
      have hn' : a ≠ b := fun h' => hn (by cases h'; rfl)
      rcases lt_or_gt_of_ne hn' with h | h
      · exact Or.inl (sameBlock i a b h x y p q hx hy hp hq)
      · exact Or.inr (sameBlock i b a h y x q p hy hx hq hp)
    · exact B.cross i j h x y p q (xbounds _ ha hx).1 (xbounds _ ha hx).2
        (ybounds _ ha hp) (xbounds _ hb hy).1 (xbounds _ hb hy).2 (ybounds _ hb hq)
  have result := EndpointSampling.family_bound S (r := r) (w := ![t,1,k])
    (fun j => by fin_cases j <;> first | exact ht | exact hk | exact Nat.one_pos)
    X Y
    (fun a ha x hx => (xbounds a ha hx).2.trans_le (B.fit a.1))
    (fun a ha y hy => B.planar_fit _ _ (ybounds a ha hy))
    (fun a _ => by
      change t ≤ (X a).card
      simp only [X, Nat.card_Ico, Nat.mul_add, Nat.mul_one]
      omega)
    (fun a _ => by
      change 1*k ≤ (Y a).card
      simp [Y, (R a.1).size a.2])
    (fun a _ x hx y hy hn => by
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨fun h => (by decide : ¬ 1 < (1 : ℕ)) h |>.elim,
        fun _ h => hn (congrArg (emb a) h)⟩)
    (fun a ha b hb hn x hx u hu y hy v hv => across a b ha hb hn x y u v hx hy hu hv)
  have size : S.card = ∑ i ∈ s, (R i).count := by
    unfold S
    rw [Finset.card_sigma]
    simp
  rw [size, Nat.cast_sum] at result
  simpa [volume, Fin.prod_univ_three] using result

private theorem sparse_rows_mass {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (s : Finset I)
    {n d p k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (sized : ∀ i ∈ s, n ≤ (B.plane i).card ∧ (B.plane i).card ≤ 2 * n)
    (wide : ∀ i ∈ s, d ≤ B.width i)
    (u : I → Finset (ℕ × ℕ)) (sub : ∀ i ∈ s, u i ⊆ B.plane i)
    (half : ∀ i ∈ s, (B.plane i).card ≤ 2 * (u i).card)
    (few : ∀ i ∈ s, ((u i).image Prod.fst).card < p * p)
    (few_budget : 4 * ((p * p) * k) ≤ n) (width_budget : (2*n) * t ≤ d * k) :
    (∑ i ∈ s, ((B.plane i).card : ℝ)) ≤
      4 * (k : ℝ) * (32 * ((volume r : ℝ) / ((t : ℝ) * k)) ^ (gridExponent / 3)) := by
  classical
  let R (i : I) := (EndpointRows.row_chunks (u i) hk).some
  have fits (i : I) (hi : i ∈ s) : t * (R i).count ≤ B.width i := by
    have hmax := (R i).upper.trans ((Finset.card_le_card (sub i hi)).trans (sized i hi).2)
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      (t * (R i).count) * k = (R i).count * k * t := by ac_rfl
      _ ≤ (2*n) * t := Nat.mul_le_mul_right t hmax
      _ ≤ d * k := width_budget
      _ ≤ _ := Nat.mul_le_mul_right _ (wide i hi)
  have count := rows_count B s hk ht u R sub fits
  have mass (i : I) (hi : i ∈ s) : (B.plane i).card ≤ 4 * ((R i).count * k) := by
    have hcap := Nat.mul_le_mul_right k (few i hi).le
    have hcut := (Nat.mul_le_mul_left 4 hcap).trans few_budget
    have hlo := (R i).lower
    have hhalf := half i hi
    have hn := (sized i hi).1
    omega
  calc
    _ ≤ ∑ i ∈ s, 4 * (k : ℝ) * ((R i).count : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : ((B.plane i).card : ℝ) ≤ 4 * ((R i).count * (k : ℝ)) := by
        exact_mod_cast mass i hi
      linarith
    _ = _ * ∑ i ∈ s, ((R i).count : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left count (by positivity)

/-- Bound the mass of blocks in a common size range by treating large matchings
and small row or column projections separately. -/
theorem window_mass {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (s : Finset I)
    {n d p k t : ℕ} (hd : 0 < d) (hp : 0 < p) (hk : 0 < k) (ht : 0 < t)
    (sized : ∀ i ∈ s, n ≤ (B.plane i).card ∧ (B.plane i).card ≤ 2 * n)
    (wide : ∀ i ∈ s, d ≤ B.width i)
    (few_budget : 4 * ((p * p) * k) ≤ n) (width_budget : (2*n) * t ≤ d * k) :
    (∑ i ∈ s, ((B.plane i).card : ℝ)) ≤
      64 * (n : ℝ) * ((volume r : ℝ) / ((d : ℝ) * p * p)) ^ (gridExponent / 3) +
      256 * (k : ℝ) * ((volume r : ℝ) / ((t : ℝ) * k)) ^ (gridExponent / 3) := by
  classical
  let large := s.filter fun i => ∃ m ⊆ B.plane i, p * p ≤ m.card ∧ EndpointRows.Matching m
  let small := s \ large
  have inLarge : large ⊆ s := Finset.filter_subset _ _
  have inSmall : small ⊆ s := Finset.sdiff_subset
  have hc := matching_blocks B large hd hp (fun i hi => wide i (inLarge hi))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have largeMass : (∑ i ∈ large, ((B.plane i).card : ℝ)) ≤
      2 * (n : ℝ) * (32 * ((volume r : ℝ) / ((d : ℝ) * p * p)) ^ (gridExponent / 3)) := by
    calc
      _ ≤ ∑ _i ∈ large, 2 * (n : ℝ) := Finset.sum_le_sum (fun i hi => by
        exact_mod_cast (sized i (inLarge hi)).2)
      _ = 2 * (n : ℝ) * large.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have witnesses (i : I) (hi : i ∈ small) : ∃ u ⊆ B.plane i,
      (B.plane i).card ≤ 2 * u.card ∧
      ((u.image Prod.fst).card < p*p ∨ (u.image Prod.snd).card < p*p) :=
    (EndpointRows.matching_or_cover (B.plane i) (p*p)).resolve_left
      (fun hm => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨inSmall hi, hm⟩))
  let u (i : I) := if hi : i ∈ small then (witnesses i hi).choose else ∅
  have prep (i : I) (hi : i ∈ small) : u i ⊆ B.plane i ∧
      (B.plane i).card ≤ 2 * (u i).card ∧
      (((u i).image Prod.fst).card < p*p ∨ ((u i).image Prod.snd).card < p*p) := by
    simpa [u, hi] using (witnesses i hi).choose_spec
  let rows := small.filter fun i => ((u i).image Prod.fst).card < p*p
  let cols := small \ rows
  have inRows : rows ⊆ small := Finset.filter_subset _ _
  have inCols : cols ⊆ small := Finset.sdiff_subset
  have rowMass := sparse_rows_mass B rows hk ht
    (fun i hi => sized i (inSmall (inRows hi))) (fun i hi => wide i (inSmall (inRows hi)))
    u (fun i hi => (prep i (inRows hi)).1) (fun i hi => (prep i (inRows hi)).2.1)
    (fun i hi => (Finset.mem_filter.mp hi).2) few_budget width_budget
  have swap_inj : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := by
    intro a b h
    simpa using congrArg Prod.swap h
  have swap_card (A : Finset (ℕ × ℕ)) : (A.image Prod.swap).card = A.card :=
    Finset.card_image_of_injective _ swap_inj
  have colMass := sparse_rows_mass B.swap cols hk ht
    (fun i hi => by simpa [Blocks.swap, swap_card] using sized i (inSmall (inCols hi)))
    (fun i hi => wide i (inSmall (inCols hi)))
    (fun i => (u i).image Prod.swap)
    (fun i hi => Finset.image_mono Prod.swap (prep i (inCols hi)).1)
    (fun i hi => by simpa [Blocks.swap, swap_card] using (prep i (inCols hi)).2.1)
    (fun i hi => by
      rw [Finset.image_image]
      exact (prep i (inCols hi)).2.2.resolve_left
        (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨inCols hi, h⟩)))
    few_budget width_budget
  have volSwap : volume ![r 0,r 2,r 1] = volume r := by
    simp [volume, Fin.prod_univ_three]
    ac_rfl
  have colMass' : (∑ i ∈ cols, ((B.plane i).card : ℝ)) ≤
      4 * (k : ℝ) * (32 * ((volume r : ℝ) / ((t : ℝ) * k)) ^ (gridExponent / 3)) := by
    simpa [Blocks.swap, swap_card, volSwap] using colMass
  let weight (i : I) : ℝ := (B.plane i).card
  have h1 : (∑ i ∈ small, weight i) + (∑ i ∈ large, weight i) = ∑ i ∈ s, weight i :=
    Finset.sum_sdiff inLarge
  have h2 : (∑ i ∈ cols, weight i) + (∑ i ∈ rows, weight i) = ∑ i ∈ small, weight i :=
    Finset.sum_sdiff inRows
  change (∑ i ∈ s, weight i) ≤ _
  linarith only [h1, h2, largeMass, rowMass, colMass']

theorem small_mass {I : Type*} {r : Fin 3 → ℕ} (B : Blocks I r) (s : Finset I)
    {n : ℕ} (sized : ∀ i ∈ s, 0 < (B.plane i).card ∧ (B.plane i).card ≤ n) :
    (∑ i ∈ s, ((B.plane i).card : ℝ)) ≤
      (n : ℝ) * (32 * (volume r : ℝ) ^ (gridExponent / 3)) := by
  have hc := EndpointSampling.family_bound s (r := r) (w := fun _ => 1) (fun _ => Nat.one_pos)
    B.coords B.plane
    (fun i _ _ hx => (Finset.mem_Ico.mp hx).2.trans_le (B.fit i))
    (fun i _ => B.planar_fit i)
    (fun i _ => by simpa [coords_card] using Nat.succ_le_of_lt (B.width_pos i))
    (fun i hi => by simpa using (sized i hi).1)
    (fun _ _ _ _ _ _ _ => ⟨fun h => (Nat.lt_irrefl _ h).elim, fun h => (Nat.lt_irrefl _ h).elim⟩)
    (fun i _ j _ hn x hx u hu y hy v hv =>
      B.cross i j hn x y u v (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2 hu
        (Finset.mem_Ico.mp hy).1 (Finset.mem_Ico.mp hy).2 hv)
  have hc' : (s.card : ℝ) ≤ 32 * (volume r : ℝ) ^ (gridExponent / 3) := by
    simpa [volume] using hc
  calc
    _ ≤ ∑ _i ∈ s, (n : ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast (sized i hi).2)
    _ = (n : ℝ) * s.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)

end EndpointPacking
end Green88
