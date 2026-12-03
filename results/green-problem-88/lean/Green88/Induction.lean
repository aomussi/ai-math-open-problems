module

public import Green88.Coarse
public import Green88.Moments
public import Green88.Power

@[expose] public section

namespace Green88

open scoped BigOperators

theorem volume_cast (r : Fin 3 → ℕ) : (volume r : ℝ) = ∏ i, (r i : ℝ) := by
  simp [volume]

private theorem sorted_axes (r : Fin 3 → ℕ) :
    ∃ i j l : Fin 3, i ≠ j ∧ r i ≤ r j ∧ r j ≤ r l ∧
      (∀ t, r i ≤ r t) ∧ volume r = r i * r j * r l := by
  have ordered (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
      (h₁ : r i ≤ r j) (h₂ : r j ≤ r l) : ∀ t, r i ≤ r t := by
    intro t
    by_cases e : t = i
    · simp [e]
    by_cases e' : t = j
    · simpa [e'] using h₁
    rw [fin3_eq_of_ne hij e e' hil.symm hjl.symm]
    exact h₁.trans h₂
  have a := le_total (r 0) (r 1)
  have b := le_total (r 0) (r 2)
  have c := le_total (r 1) (r 2)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals first
    | exact ⟨0, 1, 2, by decide, a, c, ordered 0 1 2 (by decide) (by decide) (by decide) a c,
        by simp [volume, Fin.prod_univ_three]⟩
    | exact ⟨0, 2, 1, by decide, b, c, ordered 0 2 1 (by decide) (by decide) (by decide) b c,
        by simp only [volume, Fin.prod_univ_three]; ac_rfl⟩
    | exact ⟨1, 0, 2, by decide, a, b, ordered 1 0 2 (by decide) (by decide) (by decide) a b,
        by simp only [volume, Fin.prod_univ_three]; ac_rfl⟩
    | exact ⟨1, 2, 0, by decide, c, b, ordered 1 2 0 (by decide) (by decide) (by decide) c b,
        by simp only [volume, Fin.prod_univ_three]; ac_rfl⟩
    | exact ⟨2, 0, 1, by decide, b, a, ordered 2 0 1 (by decide) (by decide) (by decide) b a,
        by simp only [volume, Fin.prod_univ_three]; ac_rfl⟩
    | exact ⟨2, 1, 0, by decide, c, a, ordered 2 1 0 (by decide) (by decide) (by decide) c a,
        by simp only [volume, Fin.prod_univ_three]; ac_rfl⟩

private theorem width_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    n ≤ k * (n / k + 1) ∧ n / k + 1 < n ∧ (n / k + 1) * k ≤ 2 * n := by
  have hk0 : 0 < k := by omega
  have hm := Nat.mod_lt n hk0
  have hd := Nat.mod_add_div n k
  have hle := Nat.div_mul_le_self n k
  have hh : n / k ≤ n / 2 := Nat.div_le_div_left hk (by decide)
  refine ⟨?_, by omega, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem group_volume {k : ℕ} {hk : 0 < k} {w r : Fin 3 → ℕ}
    (hw : ∀ i, 0 < w i) (hrw : ∀ i, r i ≤ k * w i)
    {S : Finset (Fin 3 → ℕ)} (hr : InRectangle r S)
    {B : Finset (Fin 3 → Fin k)} {x : Fin 3 → Fin k} {i : Fin 3}
    (hB : ∀ e ∈ B, ∀ j : Fin 3, j ≠ i → x j = e j) :
    volume (fun j => (projection (bunch hk w S B) j).card) ≤ B.card * volume w := by
  unfold volume
  calc
    _ ≤ ∏ j : Fin 3, (if j = i then B.card * w j else w j) :=
      Finset.prod_le_prod fun j _ => bunch_projection_le hw hrw hr hB j
    _ = _ := by
      have he (j : Fin 3) : (if j = i then B.card * w j else w j) =
          (if j = i then B.card else 1) * w j := by split_ifs <;> simp
      simp_rw [he, Finset.prod_mul_distrib]
      congr 1
      simpa only [Finset.mem_univ, ite_true] using
        Finset.prod_ite_eq' Finset.univ i (fun _ => B.card)

private theorem rectangular_step {k C : ℕ} {r : Fin 3 → ℕ}
    (hk : 2 ≤ k) (hrk : ∀ i, k < r i) {θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθ' : θ < 2 / 3) (hpow : (k : ℝ) ^ (2 - 3 * θ) = 2)
    (hC : ∀ T : Finset (Fin 3 → Fin k), PairwiseComparable T → T.card ≤ C)
    (hCsmall : 12 * (C : ℝ) ≤ (2 * (k : ℝ) ^ 2) / (16 : ℝ) ^ (16 : ℕ))
    {S : Finset (Fin 3 → ℕ)} (hS : PairwiseComparable S) (hr : InRectangle r S)
    (ih : ∀ (t : Fin 3 → ℕ) (T : Finset (Fin 3 → ℕ)), volume t < volume r →
      PairwiseComparable T → InRectangle t T → (T.card : ℝ) ≤ 2 * (volume t : ℝ) ^ θ) :
    (S.card : ℝ) ≤ 2 * (volume r : ℝ) ^ θ := by
  classical
  have hk0 : 0 < k := by omega
  have hθ0 : 0 ≤ θ := by linarith
  let w (i : Fin 3) := r i / k + 1
  have hw (i : Fin 3) : 0 < w i := Nat.zero_lt_succ _
  have hrw (i : Fin 3) : r i ≤ k * w i := (width_bounds hk (hrk i)).1
  have hwr (i : Fin 3) : w i < r i := (width_bounds hk (hrk i)).2.1
  have hwk (i : Fin 3) : w i * k ≤ 2 * r i := (width_bounds hk (hrk i)).2.2
  let V : ℝ := volume w
  have hV : 0 < V := by
    rw [show V = (volume w : ℝ) by rfl, volume_cast]
    exact Finset.prod_pos fun i _ => by exact_mod_cast hw i
  let X := Fin 3 → Fin k
  let box (e : X) := cell hk0 w S e
  let weight (e : X) : ℝ := (box e).card
  let u (e : X) (i : Fin 3) : ℝ := ((projection (box e) i).card : ℝ) / (w i : ℝ)
  let p (e : X) := ∏ i, u e i
  let A : ℝ := 2 * V ^ θ
  let K : ℝ := (k : ℝ) ^ 2
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos hV _)
  let mass (e : X) : ℝ := weight e / A
  have hmass (e : X) : 0 ≤ mass e := div_nonneg (Nat.cast_nonneg _) hA.le
  have hu (e : X) (i : Fin 3) : 0 ≤ u e i := by dsimp [u]; positivity
  have hu1 (e : X) (i : Fin 3) : u e i ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hw i)).2
    exact_mod_cast cell_projection_le hw hrw hr e i
  have hp (e : X) : 0 ≤ p e := Finset.prod_nonneg fun i _ => hu e i
  have hp1 (e : X) : p e ≤ 1 := Finset.prod_le_one₀ (fun i _ => hu e i) (fun i _ => hu1 e i)
  have hind (T : Finset (Fin 3 → ℕ)) (hTS : T ⊆ S)
      (hle : ∀ i, (projection T i).card ≤ r i)
      (hs : ∃ i, (projection T i).card < r i) :
      (T.card : ℝ) ≤ 2 * (volume fun i => (projection T i).card : ℝ) ^ θ := by
    obtain rfl | ⟨x, hx⟩ := T.eq_empty_or_nonempty
    · simpa only [Finset.card_empty, Nat.cast_zero] using
        (show 0 ≤ 2 * (volume fun i => (projection (∅ : Finset (Fin 3 → ℕ)) i).card : ℝ) ^ θ by positivity)
    have htpos (i : Fin 3) : 0 < (projection T i).card :=
      Finset.card_pos.mpr ⟨x i, mem_projection.mpr ⟨x, hx, rfl⟩⟩
    have hvlt : volume (fun i => (projection T i).card) < volume r :=
      Finset.prod_lt_prod₀ (fun i _ => htpos i) (fun i _ => hle i)
        (by obtain ⟨i, hi⟩ := hs; exact ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨U, hU, hUr, hUc⟩ := compress (comparable_subset hTS hS)
    simpa only [hUc] using ih _ U hvlt hU hUr
  have hweight (e : X) : weight e ≤ A * (p e) ^ θ := by
    have hpr (i : Fin 3) : (projection (box e) i).card < r i :=
      (cell_projection_le hw hrw hr e i).trans_lt (hwr i)
    have h := hind (box e) (cell_subset hk0 w S e) (fun i => (hpr i).le) ⟨0, hpr 0⟩
    have hpV : (volume fun i => (projection (box e) i).card : ℝ) = V * p e := by
      dsimp [V, p, u]
      rw [volume_cast, volume_cast, Finset.prod_div_distrib]
      have hwidth : (∏ i, (w i : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ => by exact_mod_cast hw i).ne'
      rw [mul_comm, div_mul_cancel₀ _ hwidth]
    rw [hpV, Real.mul_rpow hV.le (hp e), ← mul_assoc] at h
    exact h
  have hmass_sq (e : X) : mass e ^ 2 ≤ p e := by
    have h : mass e ≤ (p e) ^ θ :=
      (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using hweight e)
    calc
      _ ≤ ((p e) ^ θ) ^ (2 : ℕ) := pow_le_pow_left₀ (hmass e) h 2
      _ = (p e) ^ (θ * 2) := (Real.rpow_mul_natCast (hp e) θ 2).symm
      _ ≤ (p e) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (hp e) (hp1 e)
        (by norm_num) (by linarith)
      _ = p e := Real.rpow_one _
  have hsum_axis (i : Fin 3) : (∑ e : X, u e i) ≤ 2 * K := by
    dsimp [u]
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (show (0 : ℝ) < w i by exact_mod_cast hw i)).mpr
    have hu := sum_projection_bound hk0 w hS hr i
    have hwr' : (r i : ℝ) ≤ (k : ℝ) * w i := by exact_mod_cast hrw i
    calc
      _ ≤ (r i : ℝ) * (2 * k) := hu
      _ ≤ ((k : ℝ) * w i) * (2 * k) :=
        mul_le_mul_of_nonneg_right hwr' (by positivity)
      _ = 2 * K * (w i : ℝ) := by dsimp [K]; ring
  have hpsum : (∑ e : X, (p e) ^ (1 / 3 : ℝ)) ≤ 2 * K := by
    calc
      _ ≤ ∑ e : X, (∑ i, u e i) / 3 := Finset.sum_le_sum fun e _ => cube_root_prod_le _ (hu e)
      _ = (∑ i, ∑ e : X, u e i) / 3 := by rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ (∑ _i : Fin 3, 2 * K) / 3 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hsum_axis i) (by norm_num)
      _ = _ := by simp [nsmul_eq_mul]
  have hlow : (∑ e : X, mass e ^ (2 / 3 : ℝ)) ≤ 2 * K := by
    refine (Finset.sum_le_sum fun e _ => ?_).trans hpsum
    rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num,
      Real.rpow_natCast_mul (hmass e)]
    exact Real.rpow_le_rpow (sq_nonneg _) (hmass_sq e) (by norm_num)
  have hline_sum (x : X) (i : Fin 3) (B : Finset X) (hB : B ⊆ line Finset.univ x i) :
      (∑ e ∈ B, mass e) ≤ (B.card : ℝ) ^ θ := by
    have hline : ∀ e ∈ B, ∀ j : Fin 3, j ≠ i → x j = e j :=
      fun e he => (mem_line.mp (hB he)).2
    let T := bunch hk0 w S B
    have hT := bunch_subset hk0 w S B
    have hTle (j : Fin 3) : (projection T j).card ≤ r j :=
      projection_card_le (fun y hy t => hr y (hT hy) t) j
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> decide
    have hTlt : (projection T j).card < r j := by
      have h := bunch_projection_le (hk := hk0) hw hrw hr hline j
      rw [ite_eq_right hj] at h
      exact h.trans_lt (hwr j)
    have hvol : (volume fun j => (projection T j).card : ℝ) ≤ (B.card : ℝ) * V := by
      dsimp only [T, V]
      exact_mod_cast group_volume (hk := hk0) hw hrw hr hline
    have hsumT : (T.card : ℝ) = ∑ e ∈ B, weight e := by
      dsimp [T, weight, box]
      rw [card_bunch, Nat.cast_sum]
    dsimp [mass]
    rw [← Finset.sum_div, ← hsumT]
    apply (div_le_iff₀ hA).mpr
    calc
      (T.card : ℝ) ≤ 2 * (volume fun j => (projection T j).card : ℝ) ^ θ :=
        hind T hT hTle ⟨j, hTlt⟩
      _ ≤ 2 * ((B.card : ℝ) * V) ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hvol hθ0) (by norm_num)
      _ = (B.card : ℝ) ^ θ * A := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) hV.le]
        dsimp [A]
        ring
  have hline4 (x : X) (i : Fin 3) :
      (∑ e ∈ line Finset.univ x i, mass e ^ 4) ≤ 4 :=
    line_fourth_moment _ mass hmass hθ'.le (hline_sum x i)
  let E (f : Samples k w) := Finset.univ.filter fun e => ∀ i, f i (e i) ∈ offsets hk0 w S e i
  have hsample (f : Samples k w) : (∑ e ∈ E f, mass e ^ 4) ≤ 12 * (C : ℝ) := by
    let sample (i : Fin 3) (b : Fin k) : ℕ := b.val * w i + (f i b).val
    have hmark (e : X) (he : e ∈ E f) :
        IsMarked S (fun i => index hk0 (w i)) sample e := by
      intro i
      have he' : f i (e i) ∈ offsets hk0 w S e i := (Finset.mem_filter.mp he).2 i
      obtain ⟨y, hy, hye⟩ := mem_projection.mp (Finset.mem_filter.mp he').2
      exact ⟨y, (mem_cell.mp hy).1, (mem_cell.mp hy).2, hye⟩
    have hbound (e : X) (_he : e ∈ E f) (i : Fin 3) :
        (∑ y ∈ line (E f) e i, mass y ^ 4) ≤ 4 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => by positivity)).trans (hline4 e i)
      intro y hy
      exact mem_line.mpr ⟨Finset.mem_univ _, (mem_line.mp hy).2⟩
    obtain ⟨T, -, hc, h⟩ := select_comparable_weighted (E f) (fun e => mass e ^ 4)
      (fun e => by positivity) 4 hbound
      (fun x hx y hy => marked_comparable hS (fun i => index_mono hk0 (w i)) (hmark x hx) (hmark y hy))
    have hTc : (T.card : ℝ) ≤ C := by exact_mod_cast hC T hc
    linarith only [h, hTc]
  have hweighted := sampling_weighted_bound hw Finset.univ (offsets hk0 w S)
    (fun e => mass e ^ 4) (12 * (C : ℝ)) hsample
  have hprob (e : X) : (∏ i, ((offsets hk0 w S e i).card : ℝ)) / (∏ i, (w i : ℝ)) = p e := by
    simp_rw [card_offsets hw hrw hr]
    rw [← Finset.prod_div_distrib]
  simp only [hprob] at hweighted
  have hhigh : (∑ e : X, mass e ^ (6 : ℕ)) ≤ 12 * (C : ℝ) := by
    refine (Finset.sum_le_sum fun e _ => ?_).trans hweighted
    calc
      mass e ^ 6 = mass e ^ 2 * mass e ^ 4 := by ring
      _ ≤ p e * mass e ^ 4 := mul_le_mul_of_nonneg_right (hmass_sq e) (by positivity)
  have hmasses := sum_of_two_moments (Finset.univ : Finset X) mass hmass (sq_nonneg (k : ℝ))
    hlow (hhigh.trans hCsmall)
  have htotal : (S.card : ℝ) = A * ∑ e : X, mass e := by
    rw [← sum_cell_card hk0 w S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change weight e = A * (weight e / A)
    rw [mul_comm, div_mul_cancel₀ _ hA.ne']
  have ht : (S.card : ℝ) ≤ A * (K / 8) :=
    htotal.trans_le (mul_le_mul_of_nonneg_left hmasses hA.le)
  have hwidth : V * (k : ℝ) ^ 3 ≤ 8 * (volume r : ℝ) := by
    have h (i : Fin 3) : (w i : ℝ) * k ≤ 2 * (r i : ℝ) := by exact_mod_cast hwk i
    have hp := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i => (w i : ℝ) * k) (g := fun i => 2 * (r i : ℝ))
      (fun _ _ => by positivity) (fun i _ => h i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
    norm_num [Finset.prod_const, ← volume_cast, V] at hp ⊢
    exact hp
  have hv := rounded_volume (show (0 : ℝ) < k by exact_mod_cast hk0)
    hV.le (Nat.cast_nonneg _) hθ0 hθ'.le hwidth hpow
  dsimp [A, K] at ht
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (volume r)) θ]

/-- The rectangular induction with the two moment bounds. -/
theorem rectangular_moments {k C : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθ' : θ < 2 / 3) (hpow : (k : ℝ) ^ (2 - 3 * θ) = 2)
    (hC : ∀ T : Finset (Fin 3 → Fin k), PairwiseComparable T → T.card ≤ C)
    (hCsmall : 12 * (C : ℝ) ≤ (2 * (k : ℝ) ^ 2) / (16 : ℝ) ^ (16 : ℕ))
    (r : Fin 3 → ℕ) (S : Finset (Fin 3 → ℕ)) (hS : PairwiseComparable S) (hr : InRectangle r S) :
    (S.card : ℝ) ≤ 2 * (volume r : ℝ) ^ θ := by
  suffices h : ∀ m (t : Fin 3 → ℕ), volume t = m → ∀ T : Finset (Fin 3 → ℕ),
      PairwiseComparable T → InRectangle t T → (T.card : ℝ) ≤ 2 * (volume t : ℝ) ^ θ from
    h _ r rfl S hS hr
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t hvol T hT ht
    obtain rfl | ⟨x, hx⟩ := T.eq_empty_or_nonempty
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    by_cases hlarge : ∀ i, k < t i
    · exact rectangular_step hk hlarge hθ hθ' hpow hC hCsmall hT ht
        (fun u U hlt hU hu => ih (volume u) (hvol ▸ hlt) u rfl U hU hu)
    · push Not at hlarge
      obtain ⟨q, hq⟩ := hlarge
      obtain ⟨i, j, l, hij, hij', hjl', hmin, hvol'⟩ := sorted_axes t
      have hc : (T.card : ℝ) ≤ (t i : ℝ) * t j := by exact_mod_cast card_le_two_sides hT ht hij
      rw [hvol', Nat.cast_mul, Nat.cast_mul]
      have hipos : 0 < t i := (Nat.zero_le _).trans_lt (ht x hx i)
      exact hc.trans (small_sorted (by exact_mod_cast hipos) (by exact_mod_cast hij')
        (by exact_mod_cast hjl') (by exact_mod_cast (hmin q).trans hq) hθ hθ'.le hpow)

/-- The earlier density threshold also suffices for the rectangular bound. -/
theorem rectangular {k C : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθ' : θ < 2 / 3) (hpow : (k : ℝ) ^ (2 - 3 * θ) = 2)
    (hC : ∀ T : Finset (Fin 3 → Fin k), PairwiseComparable T → T.card ≤ C)
    (hCsmall : 3 * (groupSize : ℝ) * C ≤ eta * ((k : ℝ) ^ 2 / 32))
    (r : Fin 3 → ℕ) (S : Finset (Fin 3 → ℕ)) (hS : PairwiseComparable S) (hr : InRectangle r S) :
    (S.card : ℝ) ≤ 2 * (volume r : ℝ) ^ θ := by
  refine rectangular_moments hk hθ hθ' hpow hC ?_ r S hS hr
  have he : eta = ((2 : ℝ) ^ (36 : ℕ))⁻¹ := by
    rw [eta, show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [he] at hCsmall
  norm_num [groupSize] at hCsmall ⊢
  nlinarith only [hCsmall, sq_nonneg (k : ℝ)]

end Green88
