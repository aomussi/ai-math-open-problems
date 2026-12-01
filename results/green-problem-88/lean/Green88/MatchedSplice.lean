module

public import Green88.VariableRowComponents
public import Green88.DensityIntervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Green88.VariablePathClock.Schedule

open Finset DensityIntervals

variable {R : Type*} {length : R → ℕ} {k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop}
variable (clock : Schedule E k)

def SourceGood (s : ℝ) (v : Vertex R length) : Prop :=
  BackwardGood (clock.occupied v.1) (s⁻¹ - 1) (clock.time v)

def TargetGood (s : ℝ) (v : Vertex R length) : Prop :=
  ForwardGood (clock.occupied v.1) s⁻¹ k (clock.time v)

/-- A simple path formed by an entrance, a component path, and an exit
forces a density constraint on the two external rows. -/
theorem splice_bound {x z e f : Vertex R length} {B : List (Vertex R length)}
    {row : R} {a b : ℕ} {s : ℝ}
    (hs : 0 < s)
    (hB : DirectedPath E B) (hhead : B.head? = some e) (hlast : B.getLast? = some f)
    (htime : ∀ u ∈ B, u.1 = row ∧ a ≤ clock.time u ∧ clock.time u ≤ b)
    (hxrow : x.1 ≠ row) (hzrow : z.1 ≠ row) (hdiff : x.1 ≠ z.1)
    (enter : E x e) (leave : E f z)
    (ha : 0 < a) (hb : b ≤ k) (hap : a ≤ clock.time x) (hcp : clock.time z ≤ clock.time x)
    (hgx : clock.SourceGood s x) (hgz : clock.TargetGood s z) :
    (clock.time x : ℝ) - (clock.time z : ℝ) + 2 ≤
      s * ((clock.time x + 1 - min a (clock.time z) : ℕ) +
        (max (clock.time x) b + 1 - clock.time z : ℕ) : ℝ) := by
  classical
  let p := clock.time x
  let c := clock.time z
  let h := min a c
  let q := max p b
  have hc : 0 < c := clock.time_pos z
  have hp : p ≤ k := clock.time_cap x
  have hsc : h ≤ c := min_le_right _ _
  have hsa : h ≤ a := min_le_left _ _
  have hh : 0 < h := lt_min ha hc
  have hpq : p ≤ q := le_max_left _ _
  have hbq : b ≤ q := le_max_right _ _
  have hcq : c ≤ q := hcp.trans hpq
  have hqk : q ≤ k := max_le hp hb
  have hsp : h ≤ p := hsa.trans hap
  let aX := segment (length := length) x.1 (placed E k (h-1) x.1) (placed E k p x.1)
  let aZ := segment (length := length) z.1 (placed E k (c-1) z.1) (placed E k q z.1)
  let wx := (clock.waits x.1 h p).card
  have hwx : wx + aX.length = p+1-h := clock.segment_wait_count x.1 hh
  have hlt : placed E k (h-1) x.1 < length x.1 := by
    have hx := (clock.placed_at x).1
    change placed E k (p-1) x.1 = x.2.val at hx
    have hp' : placed E k (p-1) x.1 < length x.1 := by rw [hx]; exact x.2.isLt
    exact (placed_mono k x.1 (by omega : h-1 ≤ p-1)).trans_lt hp'
  obtain ⟨X, hX, hXlen⟩ := frontier_attained clock.cap clock.steps (placed E k (h-1)) x.1
  have hXlo := clock.frontier_lower (h-1) x.1 hlt
  have hX' : Witness E (placed E k p) x.1 (X ++ aX) :=
    hX.advance clock.steps (fun r => placed_mono k r (by omega)) (placed_bound k _ _)
  have hxlast : (X ++ aX).getLast? = some x := by
    have hx := (clock.placed_at x).2
    change placed E k p x.1 = x.2.val + 1 at hx
    rw [hX'.2.2, segment_last (by omega) (placed_bound k p x.1)]
    congr 1
    exact vertex_ext rfl (by change placed E k p x.1 - 1 = x.2.val; omega)
  have hXZ : aZ.head? = some z := by
    have hz := (clock.placed_at z).1
    change placed E k (c-1) z.1 = z.2.val at hz
    have hv : z.2.val < placed E k q z.1 := clock.time_le_iff.mp hcq
    dsimp only [aZ]
    rw [segment_head (by omega) (placed_bound k q z.1)]
    congr 1
    exact vertex_ext rfl hz
  have hBne : B ≠ [] := by
    intro he
    simp [he] at hhead
  have hZne : aZ ≠ [] := by
    intro he
    simp [he] at hXZ
  have dXB : (X ++ aX).Disjoint B := by
    apply List.disjoint_left.mpr
    intro u hu huB
    have ⟨hur, hua, _⟩ := htime u huB
    rcases List.mem_append.mp hu with hXmem | hAmem
    · have ht : clock.time u ≤ h-1 := clock.time_le_iff.mpr (hX.2.1 u hXmem)
      omega
    · exact hxrow (((clock.mem_time_segment hh).mp hAmem).1.symm.trans hur)
  have dXZ : ((X ++ aX) ++ B).Disjoint aZ := by
    apply List.disjoint_left.mpr
    intro u hu huZ
    have ⟨hur, huc, _⟩ := (clock.mem_time_segment hc).mp huZ
    rcases List.mem_append.mp hu with hUX | hUB
    · rcases List.mem_append.mp hUX with hXmem | hAmem
      · have ht : clock.time u ≤ h-1 := clock.time_le_iff.mpr (hX.2.1 u hXmem)
        omega
      · exact hdiff (((clock.mem_time_segment hh).mp hAmem).1.symm.trans hur)
    · exact hzrow (hur.symm.trans (htime u hUB).1)
  let P := ((X ++ aX) ++ B) ++ aZ
  have hP : Witness E (placed E k q) z.1 P := by
    refine ⟨DirectedPath.append_edge
      (DirectedPath.append_edge hX'.1 hB dXB hxlast hhead enter)
      (segment_path clock.steps _ _ _) dXZ
      ((List.getLast?_append_of_ne_nil _ hBne).trans hlast) hXZ leave, ?_, ?_⟩
    · intro u hu
      apply clock.time_le_iff.mp
      rcases List.mem_append.mp hu with hleft | hz
      · rcases List.mem_append.mp hleft with hx | hm
        · exact (clock.time_le_iff.mpr (hX'.2.1 u hx)).trans hpq
        · exact (htime u hm).2.2.trans hbq
      · exact ((clock.mem_time_segment hc).mp hz).2.2
    · have hz := (clock.placed_at z).1
      change placed E k (c-1) z.1 = z.2.val at hz
      have hv : z.2.val < placed E k q z.1 := clock.time_le_iff.mp hcq
      dsimp only [P]
      rw [List.getLast?_append_of_ne_nil _ hZne]
      dsimp only [aZ]
      rw [
        segment_last (by omega) (placed_bound k q z.1),
        segment_last (by omega) (placed_bound k q z.1)]
  let r := max q P.length
  have hrq : q ≤ r := le_max_left _ _
  have hrk : r ≤ k := max_le hqk (clock.cap _ hP.1)
  have hr : placed E k r z.1 = placed E k q z.1 := by
    rcases le_total P.length q with h | h
    · simp [r, max_eq_left h]
    · have he := clock.wait_through hP (P.length-q) (by omega)
      rwa [show q + (P.length-q) = r by simp [r, max_eq_right h]; omega] at he
  let wz := (clock.waits z.1 c r).card
  have hwz : wz + aZ.length = r + 1 - c := by
    have hh := clock.segment_wait_count z.1 (b := r) hc
    rwa [hr] at hh
  have hbs : (s⁻¹ - 1 + 1) * (wx : ℝ) ≤ ((p+1-h : ℕ) : ℝ) := by
    simpa only [wx, p, quiet, waits, Nat.card_Icc] using hgx h hh hsp
  have hfs : (s⁻¹ + 1) * (wz : ℝ) ≤ ((r+1-c : ℕ) : ℝ) := by
    simpa only [wz, c, quiet, waits, Nat.card_Icc] using hgz r (hcq.trans hrq) hrk
  have wx_le : (wx : ℝ) ≤ s * ((p+1-h : ℕ) : ℝ) := by
    rw [sub_add_cancel, inv_mul_eq_div] at hbs
    simpa [mul_comm] using (div_le_iff₀ hs).mp hbs
  have hsum : (wz : ℝ) + (aZ.length : ℝ) = (r : ℝ) + 1 - (c : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega)]
    exact congrArg (fun n : ℕ => (n : ℝ)) hwz
  have wz_le : (wz : ℝ) ≤ s * (aZ.length : ℝ) := by
    have he : ((r+1-c : ℕ) : ℝ) = (wz : ℝ) + (aZ.length : ℝ) := by exact_mod_cast hwz.symm
    rw [he, add_mul, one_mul, inv_mul_eq_div] at hfs
    have ht : (wz : ℝ) / s ≤ (aZ.length : ℝ) := by linarith only [hfs]
    simpa [mul_comm] using (div_le_iff₀ hs).mp ht
  have hBpos : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  have hleft : p + 1 + aZ.length ≤ P.length + wx := by
    dsimp only [P]
    simp only [List.length_append]
    omega
  have hleft' : (p : ℝ) + 1 + aZ.length ≤ (P.length : ℝ) + wx := by exact_mod_cast hleft
  have hright : (P.length : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right q P.length
  have haZ : aZ.length ≤ q+1-c := by
    have hh := clock.segment_wait_count z.1 (b := q) hc
    change (clock.waits z.1 c q).card + aZ.length = q+1-c at hh
    omega
  have haZ' : (aZ.length : ℝ) ≤ ((q+1-c : ℕ) : ℝ) := by exact_mod_cast haZ
  have hmul := mul_le_mul_of_nonneg_left haZ' hs.le
  change (p : ℝ) - (c : ℝ) + 2 ≤ s * (((p+1-h : ℕ) : ℝ) + ((q+1-c : ℕ) : ℝ))
  rw [mul_add]
  linarith only [hleft', hright, hsum, wz_le, wx_le, hmul]

end Green88.VariablePathClock.Schedule
