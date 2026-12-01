module

public import Green88.PathClock
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Green88

open Finset

/-- A rightmost failing endpoint provides an interval covering all failing
endpoints up to the next round of a disjoint cover. -/
private theorem bad_interval_endpoints {A : Type*} [LinearOrder A] [LocallyFiniteOrder A]
    (occupied : Finset A) (rate : ℕ) (bad allowed : Finset A)
    (hinside : bad ⊆ allowed ∩ occupied)
    (hwitness : ∀ x ∈ bad, ∃ a ≤ x, Icc a x ⊆ allowed ∧
      (Icc a x).card < (rate+1) * (Icc a x \ occupied).card) :
    bad.card ≤ rate * (allowed \ occupied).card := by
  classical
  induction bad using Finset.strongInductionOn generalizing allowed with
  | _ bad ih =>
    by_cases hx : bad.Nonempty
    · let x := bad.max' hx
      have hxm : x ∈ bad := max'_mem _ _
      obtain ⟨a, hax, hra, hbad⟩ := hwitness x hxm
      let left := bad.filter (· < a)
      let right := bad.filter (a ≤ ·)
      let remaining := allowed.filter (· < a)
      have hproper : left ⊂ bad := Finset.ssubset_iff_subset_ne.mpr
        ⟨filter_subset _ _, fun he => by
          have hxl : x ∈ left := he.symm ▸ hxm
          exact (not_lt_of_ge hax) (mem_filter.mp hxl).2⟩
      have hleft : left.card ≤ rate * (remaining \ occupied).card := by
        apply ih left hproper remaining
        · intro y hy
          have ⟨hyb, hya⟩ := mem_filter.mp hy
          have ⟨hyal, hyo⟩ := mem_inter.mp (hinside hyb)
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hyal, hya⟩, hyo⟩
        · intro y hy
          have ⟨hyb, hya⟩ := mem_filter.mp hy
          obtain ⟨u, huy, hsub, hf⟩ := hwitness y hyb
          exact ⟨u, huy, fun t ht => mem_filter.mpr ⟨hsub ht, (mem_Icc.mp ht).2.trans_lt hya⟩, hf⟩
      have hright : right.card ≤ (Icc a x ∩ occupied).card := card_le_card (by
        intro y hy
        have ⟨hyb, hay⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨mem_Icc.mpr ⟨hay, le_max' _ _ hyb⟩, (mem_inter.mp (hinside hyb)).2⟩)
      have hsplit := card_sdiff_add_card_eq_card
        (inter_subset_left (s₁ := Icc a x) (s₂ := occupied))
      have he : Icc a x \ (Icc a x ∩ occupied) = Icc a x \ occupied := by
        ext z
        simp
      rw [he] at hsplit
      rw [Nat.add_mul, Nat.one_mul] at hbad
      have hc : left.card + right.card = bad.card := by
        simpa only [not_lt] using card_filter_add_card_filter_not (s := bad) (p := (· < a))
      have hd : Disjoint (remaining \ occupied) (Icc a x \ occupied) := by
        rw [disjoint_left]
        intro y hy hm
        exact (not_lt_of_ge (mem_Icc.mp (mem_sdiff.mp hm).1).1) (mem_filter.mp (mem_sdiff.mp hy).1).2
      have hu : (remaining \ occupied).card + (Icc a x \ occupied).card ≤
          (allowed \ occupied).card := by
        rw [← card_union_of_disjoint hd]
        exact card_le_card (union_subset
          (sdiff_subset_sdiff_left _ (filter_subset _ _))
          (sdiff_subset_sdiff_left _ hra))
      have hz := Nat.mul_le_mul_left rate hu
      rw [Nat.mul_add] at hz
      omega
    · simp [not_nonempty_iff_eq_empty.mp hx]

namespace PathClock.Schedule

variable {R : Type*} {length k : ℕ} {E : Vertex R length → Vertex R length → Prop}
variable (clock : Schedule E k)

def BackwardGood (r : R) (p : ℕ) : Prop :=
  ∀ a, 0 < a → a ≤ p → 4 * (clock.waits r a p).card ≤ (Finset.Icc a p).card

def ForwardGood (r : R) (c : ℕ) : Prop :=
  ∀ b, c ≤ b → b ≤ k → 5 * (clock.waits r c b).card ≤ (Finset.Icc c b).card

noncomputable def badBackward (r : R) : Finset ℕ := by
  classical
  exact (clock.occupied r).filter fun t => ¬ clock.BackwardGood r t

noncomputable def badForward (r : R) : Finset ℕ := by
  classical
  exact (clock.occupied r).filter fun t => ¬ clock.ForwardGood r t

@[simp] theorem mem_badBackward {r : R} {t : ℕ} :
    t ∈ clock.badBackward r ↔ t ∈ clock.occupied r ∧ ¬ clock.BackwardGood r t := by
  classical
  simp [badBackward]

@[simp] theorem mem_badForward {r : R} {t : ℕ} :
    t ∈ clock.badForward r ↔ t ∈ clock.occupied r ∧ ¬ clock.ForwardGood r t := by
  classical
  simp [badForward]

theorem badBackward_card (r : R) : (clock.badBackward r).card ≤ 3 * (k - length) := by
  rw [← clock.waits_card r]
  apply bad_interval_endpoints (clock.occupied r) 3 (clock.badBackward r) (Icc 1 k)
  · intro t ht
    have h := (clock.mem_badBackward.mp ht).1
    exact mem_inter.mpr ⟨clock.occupied_subset r h, h⟩
  · intro t ht
    have ⟨hocc, hf⟩ := clock.mem_badBackward.mp ht
    unfold BackwardGood at hf
    push Not at hf
    obtain ⟨a, hap, hat, hbad⟩ := hf
    have htk := (mem_Icc.mp (clock.occupied_subset r hocc)).2
    refine ⟨a, hat, Icc_subset_Icc (by omega) htk, ?_⟩
    exact hbad

theorem badForward_card (r : R) : (clock.badForward r).card ≤ 4 * (k - length) := by
  rw [← clock.waits_card r]
  let allowed : Finset (OrderDual ℕ) := Icc (OrderDual.toDual k) (OrderDual.toDual 1)
  have hallowed : (show Finset ℕ from allowed) = Icc 1 k := by
    ext t
    change OrderDual.toDual t ∈ Icc (α := OrderDual ℕ) (OrderDual.toDual k) (OrderDual.toDual 1) ↔ _
    rw [mem_Icc (α := OrderDual ℕ), mem_Icc (α := ℕ)]
    exact and_comm
  rw [waits, ← hallowed]
  apply bad_interval_endpoints (A := OrderDual ℕ) (clock.occupied r) 4 (clock.badForward r) allowed
  · intro t ht
    have h := (clock.mem_badForward.mp ht).1
    exact mem_inter.mpr ⟨hallowed ▸ clock.occupied_subset r h, h⟩
  · intro t ht
    have ⟨hocc, hf⟩ := clock.mem_badForward.mp ht
    unfold ForwardGood at hf
    push Not at hf
    obtain ⟨b, htb, hbk, hbad⟩ := hf
    have ht1 := (mem_Icc.mp (clock.occupied_subset r hocc)).1
    let interval : Finset ℕ := Icc (α := OrderDual ℕ) (OrderDual.toDual b) t
    have he : interval = Icc (OrderDual.ofDual t) b := by
      ext x
      change OrderDual.toDual x ∈ Icc (α := OrderDual ℕ) (OrderDual.toDual b) t ↔
        x ∈ Icc (OrderDual.ofDual t) b
      rw [mem_Icc (α := OrderDual ℕ), mem_Icc (α := ℕ)]
      exact and_comm
    refine ⟨OrderDual.toDual b, htb, Icc_subset_Icc (α := OrderDual ℕ) hbk ht1, ?_⟩
    have hstrict : interval.card < 5 * (interval \ clock.occupied r).card := by
      rw [he]
      exact hbad
    exact hstrict

end PathClock.Schedule

open scoped BigOperators

private theorem card_two_bits {R : Type*} [Fintype R] [DecidableEq R] {a b : R} (hab : a ≠ b) :
    4 * (univ.filter (fun f : R → Bool => f a = false ∧ f b = true)).card =
      Fintype.card (R → Bool) := by
  classical
  let fixed := univ.filter (fun f : R → Bool => f a = false ∧ f b = true)
  let put (f : R → Bool) (x y : Bool) := Function.update (Function.update f a x) b y
  have hpa (f : R → Bool) (x y : Bool) : put f x y a = x := by simp [put, hab]
  have hpb (f : R → Bool) (x y : Bool) : put f x y b = y := by simp [put]
  let equiv : (R → Bool) ≃ Bool × Bool × fixed :=
    { toFun := fun f => (f a, f b, ⟨put f false true, mem_filter.mpr ⟨mem_univ _, hpa .., hpb ..⟩⟩)
      invFun := fun p => put p.2.2.val p.1 p.2.1
      left_inv := by
        intro f
        funext r
        change put (put f false true) (f a) (f b) r = f r
        by_cases ha : r = a
        · subst r
          exact hpa ..
        by_cases hb : r = b
        · subst r
          exact hpb ..
        · simp [put, ha, hb]
      right_inv := by
        rintro ⟨x, y, f⟩
        apply Prod.ext (hpa f.val x y)
        apply Prod.ext (hpb f.val x y)
        apply Subtype.ext
        funext r
        change put (put f.val x y) false true r = f.val r
        have hf : f.val a = false ∧ f.val b = true := (mem_filter.mp f.prop).2
        by_cases ha : r = a
        · subst r
          rw [hpa, hf.1]
        by_cases hb : r = b
        · subst r
          rw [hpb, hf.2]
        · simp [put, ha, hb] }
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, ← Nat.mul_assoc] using
    (Fintype.card_congr equiv).symm

/-- Some cut of the rows separates at least a quarter of the specified
ordered pairs, counting one pair for each element of the input set. -/
theorem exists_keep_quarter {R X : Type*} [Fintype R] (s : Finset X) (row witness : X → R)
    (hne : ∀ x ∈ s, row x ≠ witness x) :
    ∃ f : R → Bool, s.card ≤ 4 * (s.filter (fun x => f (row x) = false ∧ f (witness x) = true)).card := by
  classical
  let ok (f : R → Bool) (x : X) := f (row x) = false ∧ f (witness x) = true
  let kept (f : R → Bool) := (s.filter (ok f)).card
  have identity : 4 * (∑ f : R → Bool, kept f) = Fintype.card (R → Bool) * s.card := by
    have rowSum : ∀ f, kept f = ∑ x ∈ s, if ok f x then (1 : ℕ) else 0 := by
      intro f
      rw [← sum_filter]
      simp [kept]
    simp only [rowSum]
    rw [sum_comm, mul_sum]
    trans ∑ _x ∈ s, Fintype.card (R → Bool)
    · apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
      exact card_two_bits (hne x hx)
    · simp [Nat.mul_comm]
  by_contra! hn
  have hneg : ∀ f : R → Bool, 4 * kept f < s.card := hn
  have hs : (∑ f : R → Bool, 4 * kept f) < ∑ _f : R → Bool, s.card :=
    sum_lt_sum_of_nonempty (by simp : (univ : Finset (R → Bool)).Nonempty) (fun f _ => hneg f)
  rw [← mul_sum, identity] at hs
  simp [Nat.mul_comm] at hs

end Green88
