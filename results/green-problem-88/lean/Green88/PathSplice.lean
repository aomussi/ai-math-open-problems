module

public import Green88.IntervalCounts
public import Green88.RowComponents

@[expose] public section

namespace Green88.PathClock.Schedule

open Finset

variable {R : Type*} {length k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop}
variable (clock : Schedule E k)

/-- A late entrance and an early exit through a component on a third row
would give a path whose witness forces too many waits on the exit row. -/
theorem ordered_exit {x z e f : Vertex R length} {B : List (Vertex R length)}
    {row : R} {a b : ℕ}
    (hB : DirectedPath E B) (hhead : B.head? = some e) (hlast : B.getLast? = some f)
    (htime : ∀ u ∈ B, u.1 = row ∧ a ≤ clock.time u ∧ clock.time u ≤ b)
    (hxrow : x.1 ≠ row) (hzrow : z.1 ≠ row) (hdiff : x.1 ≠ z.1)
    (enter : E x e) (leave : E f z)
    (ha : 0 < a) (hb : b ≤ k) (hap : a ≤ clock.time x)
    (hspan : 2 * (b - a) ≤ 3 * (clock.time x - a))
    (hgx : clock.BackwardGood x.1 (clock.time x))
    (hgz : clock.ForwardGood z.1 (clock.time z)) :
    a + clock.time x < 2 * clock.time z := by
  classical
  let p := clock.time x
  let c := clock.time z
  change a + p < 2*c
  change a ≤ p at hap
  change 2*(b-a) ≤ 3*(p-a) at hspan
  by_contra! hn
  let s := min a c
  let q := max p b
  let d := p-c+1
  let K := q+1-c
  have hc : 0 < c := clock.time_pos z
  have hp : p ≤ k := clock.time_cap x
  have hsc : s ≤ c := min_le_right _ _
  have hsa : s ≤ a := min_le_left _ _
  have hs : 0 < s := lt_min ha hc
  have hcp : c ≤ p := by omega
  have hpq : p ≤ q := le_max_left _ _
  have hbq : b ≤ q := le_max_right _ _
  have hcq : c ≤ q := hcp.trans hpq
  have hqk : q ≤ k := max_le hp hb
  have hsp : s ≤ p := hsa.trans hap
  have hdp : p+1-s ≤ 2*d-1 := by
    dsimp [s,d]
    omega
  have hK : K ≤ 2*d-1 := by
    dsimp [K,q,d]
    omega
  let aX := segment (length := length) x.1 (placed E k (s-1) x.1) (placed E k p x.1)
  let aZ := segment (length := length) z.1 (placed E k (c-1) z.1) (placed E k q z.1)
  let wx := (clock.waits x.1 s p).card
  let wz := (clock.waits z.1 c q).card
  have hwx : wx + aX.length = p+1-s := clock.segment_wait_count x.1 hs
  have hwz : wz + aZ.length = K := clock.segment_wait_count z.1 hc
  have hbx : 4*wx ≤ p+1-s := by
    simpa only [Nat.card_Icc] using hgx s hs hsp
  have hbz : 5*wz ≤ K := by
    simpa only [Nat.card_Icc] using hgz q hcq hqk
  have hlt : placed E k (s-1) x.1 < length := by
    have hx := (clock.placed_at x).1
    change placed E k (p-1) x.1 = x.2.val at hx
    have hp' : placed E k (p-1) x.1 < length := by rw [hx]; exact x.2.isLt
    exact (placed_mono k x.1 (by omega : s-1 ≤ p-1)).trans_lt hp'
  obtain ⟨X, hX, hXlen⟩ := frontier_attained clock.cap clock.steps (placed E k (s-1)) x.1
  have hXlo := clock.frontier_lower (s-1) x.1 hlt
  have hX' : Witness E (placed E k p) x.1 (X ++ aX) :=
    hX.advance clock.steps (fun r => placed_mono k r (by omega)) (placed_bound k _ _)
  have hxlast : (X ++ aX).getLast? = some x := by
    have hx := (clock.placed_at x).2
    change placed E k p x.1 = x.2.val + 1 at hx
    rw [hX'.2.2, segment_last (by omega) (placed_bound k p x.1)]
    congr 1
    exact Prod.ext rfl (Fin.ext (by change placed E k p x.1 - 1 = x.2.val; omega))
  have hXZ : aZ.head? = some z := by
    have hz := (clock.placed_at z).1
    change placed E k (c-1) z.1 = z.2.val at hz
    have hv : z.2.val < placed E k q z.1 := clock.time_le_iff.mp hcq
    dsimp only [aZ]
    rw [segment_head (by omega) (placed_bound k q z.1)]
    congr 1
    exact Prod.ext rfl (Fin.ext hz)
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
    · have ht : clock.time u ≤ s-1 := clock.time_le_iff.mpr (hX.2.1 u hXmem)
      omega
    · exact hxrow (((clock.mem_time_segment hs).mp hAmem).1.symm.trans hur)
  have dXZ : ((X ++ aX) ++ B).Disjoint aZ := by
    apply List.disjoint_left.mpr
    intro u hu huZ
    have ⟨hur, huc, _⟩ := (clock.mem_time_segment hc).mp huZ
    rcases List.mem_append.mp hu with hUX | hUB
    · rcases List.mem_append.mp hUX with hXmem | hAmem
      · have ht : clock.time u ≤ s-1 := clock.time_le_iff.mpr (hX.2.1 u hXmem)
        omega
      · exact hdiff (((clock.mem_time_segment hs).mp hAmem).1.symm.trans hur)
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
  have hBlength : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  let y := 1+d-(wx+wz)
  have hy : 0 < y := by
    dsimp [y]
    omega
  have hPy : q+y ≤ P.length := by
    dsimp only [P]
    simp only [List.length_append]
    dsimp [y,d,K] at *
    omega
  have hk := clock.cap P hP.1
  have hqyk : q+y ≤ k := hPy.trans hk
  have hw := clock.waits_after hc hcq hP hPy
  have hbad := hgz (q+y) (by omega) hqyk
  rw [hw, Nat.card_Icc] at hbad
  change 5*(wz+y) ≤ q+y+1-c at hbad
  dsimp [K, y] at *
  omega

end Green88.PathClock.Schedule
