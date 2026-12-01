module

public import Green88.IntervalCounts
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Green88.DensityIntervals

open Finset

/-- A density test with allowance for at most one wait per indicated
number of occupied slots. -/
def quiet {α : Type*} [DecidableEq α] (occupied : Finset α) (rate : ℝ)
    (slots : Finset α) : Prop :=
  (rate + 1) * ((slots \ occupied).card : ℝ) ≤ (slots.card : ℝ)

def BackwardGood (occupied : Finset ℕ) (rate : ℝ) (t : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ t → quiet occupied rate (Icc a t)

def ForwardGood (occupied : Finset ℕ) (rate : ℝ) (k t : ℕ) : Prop :=
  ∀ b, t ≤ b → b ≤ k → quiet occupied rate (Icc t b)

theorem occupied_add_waits {α : Type*} [DecidableEq α] (slots occupied : Finset α) :
    (slots ∩ occupied).card + (slots \ occupied).card = slots.card := by
  have he : slots \ (slots ∩ occupied) = slots \ occupied := by ext x; simp
  rw [Nat.add_comm, ← he]
  exact card_sdiff_add_card_eq_card inter_subset_left

theorem quiet_union {α : Type*} [DecidableEq α] {occupied left right : Finset α} {rate : ℝ}
    (hd : Disjoint left right)
    (hl : quiet occupied rate left) (hr : quiet occupied rate right) :
    quiet occupied rate (left ∪ right) := by
  have hd' : Disjoint (left \ occupied) (right \ occupied) :=
    hd.mono sdiff_subset sdiff_subset
  have he : (left ∪ right) \ occupied = left \ occupied ∪ (right \ occupied) := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  unfold quiet at *
  rw [he, card_union_of_disjoint hd, card_union_of_disjoint hd', Nat.cast_add, Nat.cast_add,
    mul_add]
  exact add_le_add hl hr

theorem split_Icc {a b t : ℕ} (hat : a ≤ t) (htb : t ≤ b+1) :
    Icc a b = Ico a t ∪ Icc t b ∧ Disjoint (Ico a t) (Icc t b) := by
  constructor
  · ext x
    simp only [mem_Icc, mem_Ico, mem_union]
    omega
  · rw [disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (mem_Icc.mp hy).1) (mem_Ico.mp hx).2

private theorem Ico_eq_Icc_sub_one {a t : ℕ} (ht : 0 < t) : Ico a t = Icc a (t-1) := by
  ext x
  simp only [mem_Ico, mem_Icc]
  omega

/-- A failed backward test can be witnessed to the right of any preceding
slot that passes that test. -/
theorem backward_witness {occupied : Finset ℕ} {rate : ℝ} {a t : ℕ}
    (hat : a ≤ t) (ha : 1 ≤ a)
    (hboundary : a = 1 ∨ BackwardGood occupied rate (a-1))
    (hbad : ¬ BackwardGood occupied rate t) :
    ∃ l, a ≤ l ∧ l ≤ t ∧ ¬ quiet occupied rate (Icc l t) := by
  unfold BackwardGood at hbad
  push Not at hbad
  obtain ⟨l, hl, hlt, hf⟩ := hbad
  by_cases hal : a ≤ l
  · exact ⟨l, hal, hlt, hf⟩
  have hpre : quiet occupied rate (Icc l (a-1)) := by
    rcases hboundary with he | hb
    · omega
    · exact hb l hl (by omega)
  refine ⟨a, le_rfl, hat, fun hs => hf ?_⟩
  obtain ⟨he, hd⟩ := split_Icc (a := l) (b := t) (t := a) (by omega) (by omega)
  have hp : quiet occupied rate (Ico l a) := by
    rw [Ico_eq_Icc_sub_one (by omega)]
    exact hpre
  rw [he]
  exact quiet_union hd hp hs

/-- A failed forward test can be witnessed to the left of any following
slot that passes that test. -/
theorem forward_witness {occupied : Finset ℕ} {rate : ℝ} {b t k : ℕ}
    (htb : t ≤ b) (_hb : b ≤ k)
    (hboundary : b = k ∨ ForwardGood occupied rate k (b+1))
    (hbad : ¬ ForwardGood occupied rate k t) :
    ∃ u, t ≤ u ∧ u ≤ b ∧ ¬ quiet occupied rate (Icc t u) := by
  unfold ForwardGood at hbad
  push Not at hbad
  obtain ⟨u, htu, huk, hf⟩ := hbad
  by_cases hub : u ≤ b
  · exact ⟨u, htu, hub, hf⟩
  have hpost : quiet occupied rate (Icc (b+1) u) := by
    rcases hboundary with he | hg
    · omega
    · exact hg u (by omega) huk
  refine ⟨b, htb, le_rfl, fun hs => hf ?_⟩
  obtain ⟨he, hd⟩ := split_Icc (a := t) (b := u) (t := b+1) (by omega) (by omega)
  have hp : quiet occupied rate (Ico t (b+1)) := by
    simpa [Ico_eq_Icc_sub_one (Nat.succ_pos b)] using hs
  rw [he]
  exact quiet_union hd hp hpost

/-- The rightmost failing point and its witness remove a disjoint group
of waits before the recursion proceeds to the left. -/
theorem backward_budget {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (occupied : Finset α) {rate : ℝ} (hr : 0 ≤ rate) (bad allowed : Finset α)
    (hinside : bad ⊆ allowed ∩ occupied)
    (hwitness : ∀ x ∈ bad, ∃ a ≤ x, Icc a x ⊆ allowed ∧
      ¬ quiet occupied rate (Icc a x)) :
    (bad.card : ℝ) ≤ rate * ((allowed \ occupied).card : ℝ) := by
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
      have hleft : (left.card : ℝ) ≤ rate * ((remaining \ occupied).card : ℝ) := by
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
      have hright' : (right.card : ℝ) ≤ ((Icc a x ∩ occupied).card : ℝ) := by exact_mod_cast hright
      have hsplit := occupied_add_waits (Icc a x) occupied
      have hsplit' : ((Icc a x ∩ occupied).card : ℝ) + ((Icc a x \ occupied).card : ℝ) =
          ((Icc a x).card : ℝ) := by exact_mod_cast hsplit
      unfold quiet at hbad
      have hrr : (right.card : ℝ) ≤ rate * ((Icc a x \ occupied).card : ℝ) := by
        linarith only [hright', hsplit', (lt_of_not_ge hbad)]
      have hc : left.card + right.card = bad.card := by
        simpa only [not_lt] using card_filter_add_card_filter_not (s := bad) (p := (· < a))
      have hc' : (left.card : ℝ) + (right.card : ℝ) = (bad.card : ℝ) := by exact_mod_cast hc
      have hd : Disjoint (remaining \ occupied) (Icc a x \ occupied) := by
        rw [disjoint_left]
        intro y hy hm
        exact (not_lt_of_ge (mem_Icc.mp (mem_sdiff.mp hm).1).1) (mem_filter.mp (mem_sdiff.mp hy).1).2
      have hu : (remaining \ occupied).card + (Icc a x \ occupied).card ≤
          (allowed \ occupied).card := by
        rw [← card_union_of_disjoint hd]
        exact card_le_card (union_subset
          (sdiff_subset_sdiff_left _ (filter_subset _ _)) (sdiff_subset_sdiff_left _ hra))
      have hu' : ((remaining \ occupied).card : ℝ) + ((Icc a x \ occupied).card : ℝ) ≤
          ((allowed \ occupied).card : ℝ) := by exact_mod_cast hu
      rw [← hc']
      exact (add_le_add hleft hrr).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hu' hr)
    · simp only [not_nonempty_iff_eq_empty.mp hx, card_empty, Nat.cast_zero]
      exact mul_nonneg hr (Nat.cast_nonneg _)

theorem forward_budget {occupied : Finset ℕ} {rate : ℝ} (hr : 0 ≤ rate) (bad allowed : Finset ℕ)
    (hinside : bad ⊆ allowed ∩ occupied)
    (hwitness : ∀ x ∈ bad, ∃ b, x ≤ b ∧ Icc x b ⊆ allowed ∧
      ¬ quiet occupied rate (Icc x b)) :
    (bad.card : ℝ) ≤ rate * ((allowed \ occupied).card : ℝ) := by
  apply backward_budget (α := OrderDual ℕ) occupied hr bad allowed hinside
  intro x hx
  obtain ⟨b, hb, hsub, hquiet⟩ := hwitness x hx
  let interval : Finset ℕ := Icc (α := OrderDual ℕ) (OrderDual.toDual b) x
  have he : interval = Icc (OrderDual.ofDual x) b := by
    ext t
    change OrderDual.toDual t ∈ Icc (α := OrderDual ℕ) (OrderDual.toDual b) x ↔
      t ∈ Icc (OrderDual.ofDual x) b
    rw [mem_Icc (α := OrderDual ℕ), mem_Icc (α := ℕ)]
    exact and_comm
  have hsub' : interval ⊆ allowed := by rw [he]; exact hsub
  have hn : ¬ quiet occupied rate interval := by rw [he]; exact hquiet
  exact ⟨OrderDual.toDual b, hb, hsub', hn⟩

end Green88.DensityIntervals
