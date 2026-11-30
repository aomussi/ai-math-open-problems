module

public import Green88.EndpointPacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Green88
namespace EndpointPacking

open Filter
open scoped BigOperators Topology
noncomputable section

private def ε : ℝ := 1 / 10000
private def η : ℝ := 1 / 100
private def γ : ℝ := 1 / 100000
private def θ : ℝ := gridExponent / 3

private theorem two_le_eventually_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ a * (n : ℝ) ^ b := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 h) (2 / a)] with n hn
  simpa only [mul_comm] using (div_le_iff₀ ha).mp hn

private theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one x]

private structure ScaleParameters (c : ℝ) (n : ℕ) where
  d : ℕ
  p : ℕ
  k : ℕ
  t : ℕ
  hd : 0 < d
  hp : 0 < p
  hk : 0 < k
  ht : 0 < t
  wide : (d : ℝ) ≤ c * (n : ℝ) ^ (1 - ε)
  chunk : (k : ℝ) ≤ (n : ℝ) ^ η
  few : 4 * ((p * p) * k) ≤ n
  fit : (2*n) * t ≤ d * k
  dense_scale : (c / 128) * (n : ℝ) ^ (2 - ε - η) ≤ (d : ℝ) * p * p
  sparse_scale : (c / 64) * (n : ℝ) ^ (2 * η - ε) ≤ (t : ℝ) * k

private theorem large_parameters {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Nonempty (ScaleParameters c n) := by
  have threshold : ∀ᶠ n : ℕ in atTop,
      2 ≤ c * (n : ℝ) ^ (1 - ε) ∧ 2 ≤ (n : ℝ) ^ η ∧
      2 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((1 - η) / 2) ∧
      2 ≤ (c / 16) * (n : ℝ) ^ (η - ε) := by
    filter_upwards [two_le_eventually_rpow hc (by norm_num [ε] : 0 < 1 - ε),
      two_le_eventually_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num [η] : 0 < η),
      two_le_eventually_rpow (by norm_num : (0 : ℝ) < 1/4)
        (by norm_num [η] : 0 < (1 - η) / 2),
      two_le_eventually_rpow (by positivity : 0 < c / 16)
        (by norm_num [ε,η] : 0 < η - ε)] with n hd hk hp ht
    exact ⟨hd, by simpa using hk, hp, ht⟩
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 threshold
  refine ⟨max 1 n₀, by positivity, fun n hn => ?_⟩
  let x : ℝ := n
  have hx : 0 < x := by
    have h : 0 < n := by omega
    change (0 : ℝ) < n
    exact_mod_cast h
  let a := c * x ^ (1 - ε)
  let b := (1 / 4 : ℝ) * x ^ ((1 - η) / 2)
  let q := x ^ η
  let z := c / 16 * x ^ (η - ε)
  obtain ⟨ha,hq,hb,hz⟩ := h₀ n ((le_max_right 1 n₀).trans hn)
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  change 2 ≤ q at hq
  change 2 ≤ z at hz
  let d := ⌊a⌋₊
  let p := ⌊b⌋₊
  let k := ⌊q⌋₊
  let t := ⌊z⌋₊
  have dlow : a / 2 ≤ (d : ℝ) := floor_half ha
  have plow : b / 2 ≤ (p : ℝ) := floor_half hb
  have klow : q / 2 ≤ (k : ℝ) := floor_half hq
  have tlow : z / 2 ≤ (t : ℝ) := floor_half hz
  have dhi : (d : ℝ) ≤ a := Nat.floor_le (by linarith)
  have phi : (p : ℝ) ≤ b := Nat.floor_le (by linarith)
  have khi : (k : ℝ) ≤ q := Nat.floor_le (by linarith)
  have thi : (t : ℝ) ≤ z := Nat.floor_le (by linarith)
  have dpos : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  have ppos : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
  have kpos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have tpos : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have pb : x ^ ((1 - η) / 2) * x ^ ((1 - η) / 2) = x ^ (1 - η) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have pbq : x ^ (1 - η) * x ^ η = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have aq : x ^ (1 - ε) * x ^ η = x * x ^ (η - ε) := by
    rw [← Real.rpow_add hx, show 1 - ε + η = 1 + (η - ε) by ring,
      Real.rpow_add hx, Real.rpow_one]
  have planeScale : x ^ (1 - ε) * x ^ (1 - η) = x ^ (2 - ε - η) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have rowScale : x ^ (η - ε) * x ^ η = x ^ (2 * η - ε) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have few : (4 : ℝ) * (((p : ℝ) * p) * k) ≤ x := calc
    _ ≤ 4 * ((b * b) * q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul phi phi (by positivity) (by linarith))
        khi (by positivity) (by positivity)) (by norm_num)
    _ = x / 4 := by
      dsimp [b,q]
      calc
        _ = (1 / 4 : ℝ) * ((x ^ ((1 - η) / 2) * x ^ ((1 - η) / 2)) * x ^ η) := by ring
        _ = _ := by rw [pb,pbq]; ring
    _ ≤ x := by linarith
  have fit : (2 * x) * t ≤ (d : ℝ) * k := calc
    _ ≤ (2 * x) * z := mul_le_mul_of_nonneg_left thi (by positivity)
    _ = c / 8 * (x ^ (1 - ε) * x ^ η) := by dsimp [z]; rw [aq]; ring
    _ ≤ c / 4 * (x ^ (1 - ε) * x ^ η) := by
      gcongr
      linarith
    _ = (a / 2) * (q / 2) := by dsimp [a,q]; ring
    _ ≤ _ := mul_le_mul dlow klow (by linarith) (by positivity)
  have ds : c / 128 * x ^ (2 - ε - η) ≤ (d : ℝ) * p * p := calc
    _ = (a / 2) * (b / 2) * (b / 2) := by
      rw [← planeScale, ← pb]
      dsimp [a,b]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul dlow plow (by linarith) (by positivity)) plow
      (by linarith) (by positivity)
  have ss : c / 64 * x ^ (2 * η - ε) ≤ (t : ℝ) * k := calc
    _ = (z / 2) * (q / 2) := by rw [← rowScale]; dsimp [z,q]; ring
    _ ≤ _ := mul_le_mul tlow klow (by linarith) (by positivity)
  refine ⟨⟨d,p,k,t,dpos,ppos,kpos,tpos,dhi,khi,?_,?_,ds,ss⟩⟩
  · dsimp [x] at few
    exact_mod_cast few
  · dsimp [x] at fit
    exact_mod_cast fit

private theorem weighted_power {V x a d u α β : ℝ} (hV : 0 ≤ V) (hx : 1 ≤ x)
    (ha : 0 < a) (hu : u ≤ x ^ α)
    (hd : a * x ^ β ≤ d) (hexp : α - β * θ ≤ -γ) :
    u * (V / d) ^ θ ≤ (V ^ θ / a ^ θ) * x ^ (-γ) := by
  have hx₀ : 0 < x := by linarith
  have basis : 0 < a * x ^ β := by positivity
  have dpos : 0 < d := basis.trans_le hd
  have θ₀ : 0 ≤ θ := by unfold θ; linarith [one_le_gridExponent]
  have hpow : (V / d) ^ θ ≤ (V / (a * x ^ β)) ^ θ :=
    Real.rpow_le_rpow (div_nonneg hV dpos.le)
      (div_le_div_of_nonneg_left hV basis hd) θ₀
  have hr : (V / (a * x ^ β)) ^ θ = V ^ θ / a ^ θ / x ^ (β * θ) := by
    rw [Real.div_rpow hV basis.le,
      Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hx₀.le, div_div]
  calc
    _ ≤ x ^ α * (V / (a * x ^ β)) ^ θ :=
      mul_le_mul hu hpow (Real.rpow_nonneg (div_nonneg hV dpos.le) _) (by positivity)
    _ = (V ^ θ / a ^ θ) * x ^ (α - β * θ) := by
      rw [hr, Real.rpow_sub hx₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hexp) (by positivity)

/-- The masses of all size ranges have a summable geometric upper bound. -/
theorem exists_mass_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} (r : Fin 3 → ℕ) (B : Blocks I r) (s : Finset I),
      (∀ i ∈ s, 0 < (B.plane i).card) →
      (∀ i ∈ s, c * ((B.plane i).card : ℝ) ^ (1 - (1 / 10000 : ℝ)) ≤ (B.width i : ℝ)) →
      (∑ i ∈ s, ((B.plane i).card : ℝ)) ≤ C * (volume r : ℝ) ^ (gridExponent / 3) := by
  classical
  obtain ⟨n₀, hn₀, parameters⟩ := large_parameters hc
  let K : ℝ := 64 / (c / 128) ^ θ + 256 / (c / 64) ^ θ
  let ratio : ℝ := (2 : ℝ) ^ (-γ)
  have Kpos : 0 < K := by dsimp [K]; positivity
  have ratio_pos : 0 < ratio := by dsimp [ratio]; positivity
  have ratio_lt : ratio < 1 := by
    simpa [ratio] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -γ < 0 by norm_num [γ])
  let C : ℝ := 64 * (n₀ : ℝ) + K * (1 - ratio)⁻¹
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hgap : 0 < 1 - ratio := sub_pos.mpr ratio_lt
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro I r B s pos wide
  let size (i : I) := (B.plane i).card
  let level (i : I) := Nat.log 2 (size i)
  let weight (i : I) : ℝ := size i
  let big := s.filter fun i => n₀ ≤ (2 : ℕ) ^ level i
  let levels := big.image level
  let group (h : ℕ) := big.filter fun i => level i = h
  let V : ℝ := volume r
  have Vpos : 0 ≤ V := by dsimp [V]; positivity
  have sized (i : I) (hi : i ∈ s) :
      (2 : ℕ)^level i ≤ size i ∧ size i ≤ 2 * (2 : ℕ)^level i :=
    ⟨Nat.pow_log_le_self 2 (pos i hi).ne',
      by simpa [pow_succ, Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (size i)).le⟩
  have small : (∑ i ∈ s \ big, weight i) ≤ 64 * (n₀ : ℝ) * V ^ θ := by
    have h := small_mass B (s \ big) (n := 2*n₀) (fun i hi => by
      obtain ⟨hs,hbig⟩ := Finset.mem_sdiff.mp hi
      have hlt : (2 : ℕ)^level i < n₀ :=
        lt_of_not_ge (fun h => hbig (Finset.mem_filter.mpr ⟨hs,h⟩))
      exact ⟨pos i hs, (sized i hs).2.trans (Nat.mul_le_mul_left _ hlt.le)⟩)
    push_cast at h
    change (∑ i ∈ s \ big, weight i) ≤ (2 * (n₀ : ℝ)) * (32 * V ^ θ) at h
    linarith
  have dense : 1 - (2 - ε - η) * θ ≤ -γ := by
    norm_num [ε,η,θ,γ]
    linarith [gridExponent_gt_303_div_200]
  have sparse : η - (2 * η - ε) * θ ≤ -γ := by
    norm_num [ε,η,θ,γ]
    linarith [gridExponent_gt_303_div_200]
  have band (h : ℕ) (hh : h ∈ levels) : (∑ i ∈ group h, weight i) ≤ K * V ^ θ * ratio ^ h := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    let n : ℕ := 2 ^ h
    have hlarge : n₀ ≤ n := by
      have h := (Finset.mem_filter.mp hi).2
      rw [he] at h
      exact h
    obtain ⟨pp⟩ := parameters n hlarge
    have hb (j : I) (hj : j ∈ group h) : j ∈ s ∧ n ≤ size j ∧ size j ≤ 2*n := by
      obtain ⟨hb,heq⟩ := Finset.mem_filter.mp hj
      have hs := (Finset.mem_filter.mp hb).1
      exact ⟨hs, by simpa [n, heq] using sized j hs⟩
    have widen (j : I) (hj : j ∈ group h) : pp.d ≤ B.width j := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg n)
        (show (n : ℝ) ≤ size j by exact_mod_cast (hb j hj).2.1)
        (show 0 ≤ 1 - ε by norm_num [ε])
      have hh := pp.wide.trans ((mul_le_mul_of_nonneg_left h hc.le).trans (wide j (hb j hj).1))
      exact_mod_cast hh
    have estimate := window_mass B (group h) pp.hd pp.hp pp.hk pp.ht
      (fun j hj => (hb j hj).2) widen pp.few pp.fit
    have hn : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n from Nat.one_le_pow _ _ (by decide))
    have d := weighted_power (V := V) (u := (n : ℝ)) Vpos hn
      (show 0 < c / 128 by positivity) (by simp : (n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ))
      pp.dense_scale dense
    have t := weighted_power Vpos hn (show 0 < c / 64 by positivity)
      pp.chunk pp.sparse_scale sparse
    have pow_eq : (n : ℝ) ^ (-γ) = ratio ^ h := by
      calc
        _ = (2 : ℝ) ^ ((h : ℝ) * (-γ)) := by
          rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
          simp [n]
        _ = (2 : ℝ) ^ ((-γ) * (h : ℝ)) := by rw [mul_comm]
        _ = _ := by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    calc
      _ ≤ _ := estimate
      _ ≤ 64 * ((V ^ θ / (c / 128) ^ θ) * (n : ℝ) ^ (-γ)) +
          256 * ((V ^ θ / (c / 64) ^ θ) * (n : ℝ) ^ (-γ)) := by
        rw [mul_assoc (64 : ℝ), mul_assoc (256 : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left d (by norm_num : (0 : ℝ) ≤ 64))
          (mul_le_mul_of_nonneg_left t (by norm_num : (0 : ℝ) ≤ 256))
      _ = _ := by rw [pow_eq]; dsimp [K]; ring
  have geom : (∑ h ∈ levels, ratio ^ h) ≤ (1 - ratio)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ratio_pos.le ratio_lt]
    exact (summable_geometric_of_lt_one ratio_pos.le ratio_lt).sum_le_tsum _
      (fun _ _ => by positivity)
  have large : (∑ i ∈ big, weight i) ≤ (K * V ^ θ) * (1 - ratio)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := levels)
      (g := level) (s := big) (fun i hi => Finset.mem_image_of_mem level hi) weight]
    calc
      _ ≤ ∑ h ∈ levels, K * V ^ θ * ratio ^ h := Finset.sum_le_sum fun h hh => band h hh
      _ = (K * V ^ θ) * ∑ h ∈ levels, ratio ^ h := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left geom (by positivity)
  change (∑ i ∈ s, weight i) ≤ C * V ^ θ
  calc
    _ = (∑ i ∈ s \ big, weight i) + (∑ i ∈ big, weight i) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
    _ ≤ _ := add_le_add small large
    _ = _ := by dsimp [C]; ring

end
end EndpointPacking
end Green88
