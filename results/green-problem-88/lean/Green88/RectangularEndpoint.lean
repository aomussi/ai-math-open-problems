module

public import Green88.EndpointScales
public import Green88.PathEndpoint

@[expose] public section

namespace Green88
namespace ColoredTournament

open DirectedPath
open scoped BigOperators

/-- The rectangular endpoint at all triples of path caps, including
tournaments with cycles in every color deletion. -/
theorem rectangular_path_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (T : ColoredTournament (Fin m)) (r : Fin 3 → ℕ),
      (∀ i, PathBound (T.avoid i) (r i)) →
      (m : ℝ) ≤ C * (volume r : ℝ) ^ (gridExponent / 3) := by
  classical
  let ε : ℝ := 1 / 10000
  have hε : 0 < ε := by norm_num [ε]
  have hε₁ : ε ≤ 1 := by norm_num [ε]
  let c := intervalWidthFactor ε
  have hc : 0 < c := intervalWidthFactor_pos hε
  obtain ⟨C, hC, bound⟩ := EndpointPacking.exists_mass_bound hc
  refine ⟨4 / 3 * C, by positivity, ?_⟩
  intro m T r caps
  obtain ⟨w,J,_,retained⟩ := intervals_at_original_scale hε hε₁
    (Finset.univ : Finset (Fin m)) (caps 0)
  obtain ⟨f,g,hfg,injective,cross⟩ := IntervalAssignment.planar_labels T J
    (T.induced_path_bound w 1 (caps 1)) (T.induced_path_bound w 2 (caps 2))
  let V := {v // v ∈ w}
  let I := {i // i ∈ w.image J.block}
  let label (v : V) : I := ⟨J.block v.val, Finset.mem_image_of_mem _ v.prop⟩
  have exists_rep (i : I) : ∃ v : V, label v = i := by
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp i.prop
    exact ⟨⟨v,hv⟩, Subtype.ext he⟩
  choose rep hrep using exists_rep
  let start (i : I) := J.start (rep i).val
  let width (i : I) := J.stop (rep i).val - start i
  have endpoint (i : I) : start i + width i = J.stop (rep i).val := by
    have h := (J.proper _ (rep i).prop).1
    dsimp [start, width]
    omega
  let members (i : I) := (Finset.univ : Finset V).filter fun v => label v = i
  let coord (v : V) := (f v,g v)
  let plane (i : I) := (members i).image coord
  have label_mem {i : I} {v : V} (hv : v ∈ members i) : label v = i :=
    (Finset.mem_filter.mp hv).2
  have same_interval {v : V} {i : I} (hv : v ∈ members i) :
      J.start v.val = start i ∧ J.stop v.val = start i + width i := by
    have heq : label v = label (rep i) := (label_mem hv).trans (hrep i).symm
    have h := J.same _ v.prop _ (rep i).prop (congrArg Subtype.val heq)
    exact ⟨h.1, h.2.trans (endpoint i).symm⟩
  let B : EndpointPacking.Blocks I r :=
    { start := start
      width := width
      plane := plane
      width_pos := fun i => Nat.sub_pos_of_lt (J.proper _ (rep i).prop).1
      fit := fun i => (endpoint i).trans_le (J.proper _ (rep i).prop).2
      planar_fit := fun i y hy => by
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
        exact hfg v
      cross := fun i j hn x y u v hx h'x hu hy h'y hv => by
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
        have hne : J.block a.val ≠ J.block b.val := fun h =>
          hn ((label_mem ha).symm.trans ((Subtype.ext h).trans (label_mem hb)))
        have hi := same_interval ha
        have hj := same_interval hb
        exact cross a b x y hne (hi.1.trans_le hx) (h'x.trans_le hi.2.symm.le)
          (hj.1.trans_le hy) (h'y.trans_le hj.2.symm.le) }
  have plane_card (i : I) : (plane i).card =
      (w.filter fun v => J.block v = J.block (rep i).val).card := by
    have himage : (members i).image (Subtype.val : V → Fin m) =
        w.filter fun v => J.block v = J.block (rep i).val := by
      ext v
      constructor
      · intro hv
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨a.prop,
          congrArg Subtype.val ((label_mem ha).trans (hrep i).symm)⟩
      · intro hv
        obtain ⟨hw,hb⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_image.mpr ⟨⟨v,hw⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Subtype.ext hb).trans (hrep i)⟩, rfl⟩
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_image_of_injective _ injective
  have nonempty (i : I) : 0 < (plane i).card := by
    apply Finset.card_pos.mpr
    exact ⟨coord (rep i), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrep i⟩)⟩
  have wide (i : I) : c * ((plane i).card : ℝ) ^ (1 - ε) ≤ (width i : ℝ) := by
    rw [plane_card]
    exact J.room _ (rep i).prop
  have count : ∑ i : I, (plane i).card = w.card := by
    have card (i : I) : (plane i).card = (members i).card :=
      Finset.card_image_of_injective _ injective
    simp only [card]
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset I))
      (f := label) (fun _ _ => Finset.mem_univ _)
    simpa [V, members] using h.symm
  have hb := bound r B (Finset.univ : Finset I) (fun i _ => nonempty i)
    (fun i _ => wide i)
  have count' : ∑ i : I, ((plane i).card : ℝ) = w.card := by exact_mod_cast count
  change (∑ i : I, ((plane i).card : ℝ)) ≤ _ at hb
  rw [count'] at hb
  have hret : (3 : ℝ) * m ≤ 4 * w.card := by
    exact_mod_cast (show 3 * m ≤ 4 * w.card by simpa using retained)
  nlinarith only [hret, hb]

/-- Theorem 3, expressed using the exact longest path in each deletion. -/
theorem rectangular_path_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (T : ColoredTournament (Fin m)),
      (m : ℝ) ≤ C * (volume T.pathLength : ℝ) ^ (gridExponent / 3) := by
  obtain ⟨C,hC,h⟩ := rectangular_path_cap
  refine ⟨C,hC, fun m T => h m T T.pathLength ?_⟩
  intro i p hp
  exact longest_bound (T.avoid i) p hp

/-- The guaranteed color-avoiding path attains the optimal exponent without
logarithmic loss, at every positive order. -/
theorem path_lower_bound_at_optimal_exponent :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ (1 / gridExponent) ≤ guaranteedPath m := by
  obtain ⟨C, hC, hrect⟩ := rectangular_path_cap
  let e : ℝ := 1 / gridExponent
  have hρ : 0 < gridExponent := (by norm_num : (0 : ℝ) < 1).trans_le one_le_gridExponent
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hCe : 0 < C ^ e := Real.rpow_pos_of_pos hC _
  refine ⟨(C ^ e)⁻¹, inv_pos.mpr hCe, ?_⟩
  intro m _
  obtain ⟨T, hT⟩ := guaranteedPath_attained m
  let L : ℝ := guaranteedPath m
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h := hrect m T (fun _ => guaranteedPath m) ((T.maxPathLength_le_iff).mp hT)
  have hvol : (volume (fun _ => guaranteedPath m) : ℝ) = L ^ (3 : ℕ) := by
    simp [volume, L]
  rw [hvol] at h
  have hpow : (L ^ (3 : ℕ)) ^ (gridExponent / 3) = L ^ gridExponent := by
    rw [← Real.rpow_natCast_mul hL 3 (gridExponent / 3)]
    congr 1
    norm_num
    ring
  rw [hpow] at h
  have hr : gridExponent * e = 1 := by dsimp [e]; field_simp
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hraise := Real.rpow_le_rpow hm₀ h he
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hL _),
      ← Real.rpow_mul hL, hr, Real.rpow_one] at hraise
  exact (inv_mul_le_iff₀ hCe).mpr hraise

end ColoredTournament
end Green88
