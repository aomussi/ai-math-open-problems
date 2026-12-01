module

public import Green88.MatchedRows
public import Green88.PairedCandidates

@[expose] public section

namespace Green88.MatchedComparison

open Finset

/-- A cut separates at least half of the specified pairs of rows. -/
theorem exists_separate_half {R X : Type*} [Fintype R] (S : Finset X)
    (row blocker : X → R) (hne : ∀ x ∈ S, row x ≠ blocker x) :
    ∃ f : R → Bool, S.card ≤ 2 * (S.filter (fun x => f (row x) ≠ f (blocker x))).card := by
  classical
  let D := S ×ˢ (univ : Finset Bool)
  let head (x : X × Bool) := if x.2 then row x.1 else blocker x.1
  let tail (x : X × Bool) := if x.2 then blocker x.1 else row x.1
  obtain ⟨f, h⟩ := exists_keep_quarter D head tail (by
    intro x hx
    have he := hne x.1 (mem_product.mp hx).1
    cases e : x.2 <;> simp [head,tail,e,he,he.symm])
  let picked := D.filter (fun x => f (head x) = false ∧ f (tail x) = true)
  let sep := S.filter (fun x => f (row x) ≠ f (blocker x))
  have hb : picked.card ≤ sep.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have hm := mem_filter.mp hx
      refine mem_filter.mpr ⟨(mem_product.mp hm.1).1, ?_⟩
      intro he
      cases e : x.2 <;> simp [head,tail,e,he] at hm
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hxy
      change x = y at hxy
      subst y
      have hi := (mem_filter.mp hx).2
      have hj := (mem_filter.mp hy).2
      cases i <;> cases j <;> simp [head,tail] at hi hj ⊢
      · rw [hi.1] at hj
        exact Bool.false_ne_true hj.2
      · rw [hj.1] at hi
        exact Bool.false_ne_true hi.2
  have hc : D.card = S.card*2 := by simp [D, card_product]
  change D.card ≤ 4*picked.card at h
  rw [hc] at h
  refine ⟨f,?_⟩
  change S.card ≤ 2*sep.card
  omega

theorem gap_splice_strict {s : ℝ} (hs : Admissible s)
    {a b u v p c : ℕ} (hau : a ≤ u) (hvb : v ≤ b)
    (hg : u+offset s (a,b) ≤ v) (hvp : v ≤ p) (hcu : c ≤ u) :
    s * ((p+1-min a c : ℕ) + (max p b+1-c : ℕ) : ℝ) < (p : ℝ)-(c : ℝ)+2 := by
  have h₀ : 0 < 1-s := by linarith only [hs.2.1]
  have h₁ : 0 ≤ 1-2*s := by linarith only [hs.2.1]
  have hab : a ≤ b := by omega
  have hsp : (1-s)*separation s = s := by
    unfold separation
    field_simp [h₀.ne']
  have hf : separation s * ((b-a : ℕ) : ℝ) < (offset s (a,b) : ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hr : (u : ℝ) + (offset s (a,b) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hg
  have hf' := mul_lt_mul_of_pos_left hf h₀
  rw [← mul_assoc, hsp, Nat.cast_sub hab] at hf'
  have hgap : s * ((b : ℝ)-(a : ℝ)) < (1-s)*((v : ℝ)-(u : ℝ)+2) := by
    have he : 0 ≤ (v : ℝ)-(u : ℝ)+1-(offset s (a,b) : ℝ) := by linarith only [hr]
    nlinarith only [hf', mul_nonneg h₀.le he]
  have hmin : (a : ℝ)+(c : ℝ) ≤ (min a c : ℕ)+(u : ℝ) := by
    exact_mod_cast (show a+c ≤ min a c+u by omega)
  have hmax : (max p b : ℕ)+(v : ℝ) ≤ (b : ℝ)+(p : ℝ) := by
    exact_mod_cast (show max p b+v ≤ b+p by omega)
  have hspan : ((p+1-min a c : ℕ) : ℝ) + ((max p b+1-c : ℕ) : ℝ) ≤
      (v : ℝ)-(u : ℝ)+2+((b : ℝ)-(a : ℝ))+
        2*((p : ℝ)-(v : ℝ)+(u : ℝ)-(c : ℝ)) := by
    simp only [Nat.cast_sub (by omega : min a c ≤ p+1),
      Nat.cast_sub (by omega : c ≤ max p b+1),Nat.cast_add,Nat.cast_one]
    linarith only [hmin,hmax]
  have hδ : 0 ≤ (p : ℝ)-(v : ℝ)+(u : ℝ)-(c : ℝ) := by
    have h₁ : (v : ℝ) ≤ p := by exact_mod_cast hvp
    have h₂ : (c : ℝ) ≤ u := by exact_mod_cast hcu
    linarith only [h₁,h₂]
  nlinarith only [mul_le_mul_of_nonneg_left hspan hs.1.le, hgap, mul_nonneg h₁ hδ]

end Green88.MatchedComparison

namespace Green88.VariablePathClock.Schedule

open MatchedComparison Finset

variable {R : Type*} [Fintype R] {length : R → ℕ} {k : ℕ}
variable {E : Vertex R length → Vertex R length → Prop} {clock : Schedule E k}

theorem matched_obstructions {s : ℝ} (hs : Admissible s) (P : clock.MatchedPairs s)
    {p : Vertex R length × Vertex R length} (hp : p ∈ P.pairs)
    {x y : Vertex R length}
    (hx : clock.Inbound s p.2 x) (htx : clock.time p.2 ≤ clock.time x)
    (hy : clock.Outbound s p.1 y) (hty : clock.time y ≤ clock.time p.1) :
    x.1 = y.1 := by
  obtain ⟨_,_,hC,hg⟩ := P.good p hp
  obtain ⟨hxrow,hxG,e,he,hEntry⟩ := hx
  obtain ⟨hyrow,hyG,f,hf,hExit⟩ := hy
  have hrow := congrArg (fun v : Vertex R length => v.1) hC
  change p.1.1 = p.2.1 at hrow
  have hs' := clock.span_same hC
  by_contra hn
  obtain ⟨path,hpath,he',hf',htime⟩ := clock.path_inside (he.trans hC.symm) hf
  have hu := clock.in_span p.1
  have hv := clock.in_span p.2
  rw [← hs'.2] at hv
  have hu' : clock.time p.1 ≤ clock.time p.2 := by omega
  have hlt := gap_splice_strict hs hu.1 hv.2 hg htx hty
  have hle := clock.splice_bound hs.1 hpath he' hf'
    (fun u hu => let h := htime u hu; ⟨h.1,(mem_Icc.mp h.2).1,(mem_Icc.mp h.2).2⟩)
    (fun h => hxrow (h.trans hrow)) hyrow hn hEntry hExit
    (clock.lower_pos _) (clock.upper_cap _) (hu.1.trans (hu'.trans htx))
    (hty.trans (hu'.trans htx)) hxG hyG
  exact (not_lt_of_ge hle) hlt

end Green88.VariablePathClock.Schedule

namespace Green88.ColoredTournament

open Finset DirectedPath VariablePathClock MatchedComparison
open scoped BigOperators

variable {R : Type*} [Fintype R] {length : R → ℕ}

private theorem role_count {V X : Type*} [DecidableEq V] (P : Finset X)
    (f : X → V) (h : Set.InjOn f (P : Set X)) (S : Finset V) :
    (∑ p ∈ P, if f p ∈ S then (1 : ℕ) else 0) ≤ S.card := by
  classical
  rw [← sum_filter]
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
  exact card_le_card_of_injOn f (fun p hp => (mem_filter.mp hp).2)
    (h.mono (show (↑(P.filter _) : Set X) ⊆ P from filter_subset _ _))

set_option maxHeartbeats 1000000 in
private theorem matched_pairs_le (T : ColoredTournament (Vertex R length)) (n : Fin 3 → ℕ)
    (hb : ∀ i, PathBound (T.avoid i) (n i)) (clock : Schedule (T.avoid 0) (n 0))
    {s : ℝ} (hs : Admissible s) (P : clock.MatchedPairs s) :
    P.pairs.card ≤ 8 * boxMaximum n := by
  classical
  let In (p : Vertex R length × Vertex R length) (x : Vertex R length) :=
    clock.Inbound s p.2 x ∧ clock.time p.2 ≤ clock.time x
  let Out (p : Vertex R length × Vertex R length) (y : Vertex R length) :=
    clock.Outbound s p.1 y ∧ clock.time y ≤ clock.time p.1
  let both (p : Vertex R length × Vertex R length) := (∃ x, In p x) ∧ (∃ y, Out p y)
  let D := P.pairs.filter both
  let blocker (p : Vertex R length × Vertex R length) : R :=
    if h : ∃ x, In p x then (Classical.choose h).1 else p.1.1
  have hblock (p : Vertex R length × Vertex R length) (hp : p ∈ P.pairs) (hd : both p) :
      blocker p ≠ p.2.1 ∧
      (∀ x, In p x → x.1 = blocker p) ∧ (∀ y, Out p y → y.1 = blocker p) := by
    have hh : ∃ x, In p x := hd.1
    have hm := Classical.choose_spec hh
    rw [show blocker p = (Classical.choose hh).1 by unfold blocker; rw [dite_eq_left hh]]
    refine ⟨hm.1.1, ?_, ?_⟩
    · obtain ⟨y,hy⟩ := hd.2
      intro x hx
      exact (clock.matched_obstructions hs P hp hx.1 hx.2 hy.1 hy.2).trans
        (clock.matched_obstructions hs P hp hm.1 hm.2 hy.1 hy.2).symm
    · intro y hy
      exact (clock.matched_obstructions hs P hp hm.1 hm.2 hy.1 hy.2).symm
  obtain ⟨bits, hsep⟩ := exists_separate_half D (fun p => p.1.1) blocker (by
    intro p hp
    have hp' := mem_filter.mp hp
    have hrow := congrArg (fun v : Vertex R length => v.1) (P.good p hp'.1).2.2.1
    change p.1.1 = p.2.1 at hrow
    rw [hrow]
    exact ((hblock p hp'.1 hp'.2).1).symm)
  let early (b : Bool) := clock.earlyCandidates s (fun r => bits r = b)
  let late (b : Bool) := clock.lateCandidates s (fun r => bits r = b)
  let separated (p : Vertex R length × Vertex R length) := bits p.1.1 ≠ bits (blocker p)
  let count (p : Vertex R length × Vertex R length) :=
    (if p.1 ∈ early false then 1 else 0) + (if p.2 ∈ late false then 1 else 0) +
    (if p.1 ∈ early true then 1 else 0) + (if p.2 ∈ late true then 1 else 0)
  have hneed (p : Vertex R length × Vertex R length) (hp : p ∈ P.pairs) :
      (if ¬ both p then 1 else 0) + (if both p ∧ separated p then 2 else 0) ≤ count p := by
    obtain ⟨hf,hb',he,_⟩ := P.good p hp
    have hrow := congrArg (fun v : Vertex R length => v.1) he
    change p.1.1 = p.2.1 at hrow
    by_cases hd : both p
    · by_cases hq : separated p
      · have hl : p.2 ∈ late (bits p.1.1) := clock.mem_lateCandidates.mpr
          ⟨by rw [hrow], hb', by
            rintro ⟨x,hx,hxIn,hxT⟩
            rw [(hblock p hp hd).2.1 x ⟨hxIn,hxT⟩] at hx
            exact hq hx.symm⟩
        have hr : p.1 ∈ early (bits p.1.1) := clock.mem_earlyCandidates.mpr
          ⟨rfl,hf,by
            rintro ⟨y,hy,hyOut,hyT⟩
            rw [(hblock p hp hd).2.2 y ⟨hyOut,hyT⟩] at hy
            exact hq hy.symm⟩
        rcases Bool.eq_false_or_eq_true (bits p.1.1) with hh | hh <;>
          rw [hh] at hl hr <;> simp [hd,hq,count,hl,hr] <;> omega
      · simp [hd,hq]
    · by_cases hi : ∃ x, In p x
      · have ho : ¬ ∃ y, Out p y := fun h => hd ⟨hi,h⟩
        have hr : p.1 ∈ early (bits p.1.1) := clock.mem_earlyCandidates.mpr
          ⟨rfl,hf,by rintro ⟨y,_,h₁,h₂⟩; exact ho ⟨y,h₁,h₂⟩⟩
        rcases Bool.eq_false_or_eq_true (bits p.1.1) with hh | hh <;>
          rw [hh] at hr <;> simp [hd,count,hr] <;> omega
      · have hl : p.2 ∈ late (bits p.1.1) := clock.mem_lateCandidates.mpr
          ⟨by rw [hrow],hb',by rintro ⟨x,_,h₁,h₂⟩; exact hi ⟨x,h₁,h₂⟩⟩
        rcases Bool.eq_false_or_eq_true (bits p.1.1) with hh | hh <;>
          rw [hh] at hl <;> simp [hd,count,hl] <;> omega
  have hlow := sum_le_sum (s := P.pairs) hneed
  have hsplit := card_filter_add_card_filter_not (s := P.pairs) (p := both)
  have hsame : P.pairs.filter (fun p => both p ∧ separated p) = D.filter separated := by
    ext x
    simp [D,and_assoc]
  have hFirst : (∑ p ∈ P.pairs, if ¬both p then (1 : ℕ) else 0) =
      (P.pairs.filter (fun p => ¬both p)).card := by
    rw [← sum_filter]
    simp
  have hSecond : (∑ p ∈ P.pairs, if both p ∧ separated p then (2 : ℕ) else 0) =
      2*(D.filter separated).card := by
    rw [← sum_filter,hsame]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,hFirst,hSecond] at hlow
  have h₁ := role_count P.pairs Prod.fst P.targets (early false)
  have h₂ := role_count P.pairs Prod.snd P.sources (late false)
  have h₃ := role_count P.pairs Prod.fst P.targets (early true)
  have h₄ := role_count P.pairs Prod.snd P.sources (late true)
  have b₁ : (early false).card ≤ 2 * boxMaximum n := early_candidate_count T n hb clock s _
  have b₂ : (late false).card ≤ 2 * boxMaximum n := late_candidate_count T n hb clock s _
  have b₃ : (early true).card ≤ 2 * boxMaximum n := early_candidate_count T n hb clock s _
  have b₄ : (late true).card ≤ 2 * boxMaximum n := late_candidate_count T n hb clock s _
  change D.card ≤ 2*(D.filter separated).card at hsep
  change D.card + _ = _ at hsplit
  simp only [count,sum_add_distrib] at hlow
  omega

/-- Packing for disjoint paths with different prescribed lengths. -/
theorem pack_matched_paths_zero (T : ColoredTournament (Vertex R length)) (n : Fin 3 → ℕ)
    (hb : ∀ i, PathBound (T.avoid i) (n i)) (steps : Steps (T.avoid 0))
    {s : ℝ} (hs : Admissible s) :
    (Fintype.card (Vertex R length) : ℝ) ≤ gridCoefficient s * (boxMaximum n : ℝ) +
      deficitCoefficient s * (((∑ r : R, (n 0-length r)) : ℕ) : ℝ) := by
  let clock : Schedule (T.avoid 0) (n 0) := ⟨steps,hb 0⟩
  obtain ⟨P⟩ := clock.exists_matchedPairs hs
  have hupper : (P.pairs.card : ℝ) ≤ 8 * (boxMaximum n : ℝ) := by
    exact_mod_cast matched_pairs_le T n hb clock hs P
  have hZ := sub_pos.mpr (separation_lt_one hs)
  let e : ℝ := (((∑ r : R, (n 0-length r)) : ℕ) : ℝ)
  let x : ℝ := Fintype.card (Vertex R length)
  have h : x-deficitCoefficient s*e ≤ 8*(boxMaximum n : ℝ)/(1-separation s) := by
    apply (le_div_iff₀ hZ).mpr
    rw [mul_comm (x-deficitCoefficient s*e)]
    exact P.lower_bound.trans hupper
  rw [gridCoefficient_eq hs]
  exact (sub_le_iff_le_add.mp h).trans_eq (by ring)

end Green88.ColoredTournament
