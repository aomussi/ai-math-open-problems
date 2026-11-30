module

public import Green88.GridExponentWitness
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Green88
namespace EndpointRows

open scoped BigOperators

/-- A matching in the bipartite graph of occupied grid positions. -/
def Matching (s : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (s : Set (ℕ × ℕ))

/-- Endpoints of a maximal matching cover the bipartite graph. -/
theorem matching_or_cover (s : Finset (ℕ × ℕ)) (k : ℕ) :
    (∃ m ⊆ s, k ≤ m.card ∧ Matching m) ∨
      (∃ u ⊆ s, s.card ≤ 2 * u.card ∧
        ((u.image Prod.fst).card < k ∨ (u.image Prod.snd).card < k)) := by
  classical
  let candidates := s.powerset.filter Matching
  have hn : candidates.Nonempty := ⟨∅, by simp [candidates, Matching]⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image candidates Finset.card hn
  have hsub : m ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
  have hmatch : Matching m := (Finset.mem_filter.mp hm).2
  by_cases h : k ≤ m.card
  · exact Or.inl ⟨m, hsub, h, hmatch⟩
  have cover (p : ℕ × ℕ) (hp : p ∈ s) :
      p.1 ∈ m.image Prod.fst ∨ p.2 ∈ m.image Prod.snd := by
    by_contra hn
    have left : p.1 ∉ m.image Prod.fst := fun h' => hn (Or.inl h')
    have right : p.2 ∉ m.image Prod.snd := fun h' => hn (Or.inr h')
    have np : p ∉ m := fun h' => left (Finset.mem_image_of_mem _ h')
    have extend {f : ℕ × ℕ → ℕ} (inj : Set.InjOn f (m : Set (ℕ × ℕ)))
        (nf : f p ∉ m.image f) : Set.InjOn f (insert p m : Finset (ℕ × ℕ)) := by
      intro a ha b hb he
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (nf (he.symm ▸ Finset.mem_image_of_mem f hb)).elim
      · exact (nf (he ▸ Finset.mem_image_of_mem f ha)).elim
      · exact inj ha hb he
    have enlarged : insert p m ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hsub),
        extend hmatch.1 left, extend hmatch.2 right⟩
    have h' := hmax (insert p m) enlarged
    rw [Finset.card_insert_of_notMem np] at h'
    omega
  let rows := s.filter fun p => p.1 ∈ m.image Prod.fst
  let cols := s.filter fun p => p.2 ∈ m.image Prod.snd
  have hs : s = rows ∪ cols := by
    ext p
    simp only [rows, cols, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp => (cover p hp).imp (And.intro hp) (And.intro hp), fun hc => hc.elim And.left And.left⟩
  have hsize : s.card ≤ rows.card + cols.card := hs ▸ Finset.card_union_le rows cols
  have cap {f : ℕ × ℕ → ℕ} :
      ((s.filter fun p => f p ∈ m.image f).image f).card < k := by
    have hs' : (s.filter fun p => f p ∈ m.image f).image f ⊆ m.image f := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    exact ((Finset.card_le_card hs').trans Finset.card_image_le).trans_lt (by omega)
  by_cases hrc : cols.card ≤ rows.card
  · exact Or.inr ⟨rows, Finset.filter_subset _ _, by omega, Or.inl cap⟩
  · exact Or.inr ⟨cols, Finset.filter_subset _ _, by omega, Or.inr cap⟩

/-- Equal-sized groups of columns within each row, listed in row order. -/
structure RowChunks (s : Finset (ℕ × ℕ)) (k : ℕ) where
  count : ℕ
  row : Fin count → ℕ
  columns : Fin count → Finset ℕ
  size : ∀ j, (columns j).card = k
  belongs : ∀ j z, z ∈ columns j → (row j,z) ∈ s
  ordered : ∀ i j, i < j → row i < row j ∨
    (row i = row j ∧ ∀ x ∈ columns i, ∀ y ∈ columns j, x < y)
  upper : count * k ≤ s.card
  lower : s.card ≤ count * k + (s.image Prod.fst).card * k

private theorem orderEmb_cast {a b : Finset ℕ} (h : a = b) (j : Fin a.card) :
    a.orderEmbOfFin rfl j = b.orderEmbOfFin rfl (j.cast (congrArg Finset.card h)) := by
  subst b
  rfl

theorem row_chunks (s : Finset (ℕ × ℕ)) {k : ℕ} (hk : 0 < k) :
    Nonempty (RowChunks s k) := by
  classical
  let rows := s.image Prod.fst
  let cols (y : ℕ) := (s.filter fun p => p.1 = y).image Prod.snd
  let raw := rows.sigma fun y => Finset.range ((cols y).card / k)
  let encode : (Σ _ : ℕ, ℕ) ↪ (ℕ ×ₗ ℕ) :=
    ⟨fun a => toLex (a.1,a.2), by
      intro a b h
      cases a with
      | mk a j =>
        cases b with
        | mk b l =>
          have h' : (a,j) = (b,l) := congrArg ofLex h
          cases h'
          rfl⟩
  let C := raw.map encode
  let label (i : Fin C.card) := ofLex (C.orderEmbOfFin rfl i)
  have label_bound (i : Fin C.card) : (label i).2 < (cols (label i).1).card / k := by
    have hi := C.orderEmbOfFin_mem rfl i
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hi
    have hh : (a.1,a.2) = label i := congrArg ofLex he
    have hl := Finset.mem_range.mp (Finset.mem_sigma.mp ha).2
    simpa [← hh] using hl
  have count_id : C.card = ∑ y ∈ rows, (cols y).card / k := by
    simp [C, raw, Finset.card_sigma]
  have sum_id : s.card = ∑ y ∈ rows, (cols y).card := by
    have h (y : ℕ) :
        (cols y).card = (s.filter fun p => p.1 = y).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
    simp only [h]
    exact Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem Prod.fst ha)
  let index (i : Fin C.card) (j : Fin k) : Fin (cols (label i).1).card :=
    ⟨(label i).2 * k + j.val, by
      have hb := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (label_bound i))
      have hz := Nat.div_mul_le_self (cols (label i).1).card k
      have hj := j.isLt
      rw [Nat.succ_mul] at hb
      omega⟩
  let emb (i : Fin C.card) : Fin k ↪ ℕ :=
    ⟨fun j => (cols (label i).1).orderEmbOfFin rfl (index i j), by
      intro x y h
      have h' := (cols (label i).1).orderEmbOfFin rfl |>.injective h
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val h')⟩
  let ys (i : Fin C.card) := Finset.univ.map (emb i)
  have belongs (i : Fin C.card) {z : ℕ} (hz : z ∈ ys i) : ((label i).1,z) ∈ s := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    have hm := (cols (label i).1).orderEmbOfFin_mem rfl (index i j)
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
    have h : p = ((label i).1, (emb i) j) := Prod.ext hr he
    exact h ▸ hp
  refine ⟨⟨C.card, fun i => (label i).1, ys, fun i => by simp [ys],
    fun i _ h => belongs i h, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have hlt := (C.orderEmbOfFin rfl).strictMono hij
    rcases Prod.Lex.lt_iff.mp hlt with hrow | ⟨he, hc⟩
    · exact Or.inl hrow
    · refine Or.inr ⟨he, ?_⟩
      change (label i).2 < (label j).2 at hc
      change (label i).1 = (label j).1 at he
      intro x hx y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
      have hkeys : (label i).2 * k + a.val < (label j).2 * k + b.val := by
        have hb := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hc)
        have ha := a.isLt
        rw [Nat.succ_mul] at hb
        omega
      change (cols (label i).1).orderEmbOfFin rfl (index i a) <
        (cols (label j).1).orderEmbOfFin rfl (index j b)
      rw [orderEmb_cast (congrArg cols he)]
      exact (cols (label j).1).orderEmbOfFin rfl |>.strictMono hkeys
  · rw [count_id, Finset.sum_mul, sum_id]
    exact Finset.sum_le_sum fun y _ => Nat.div_mul_le_self _ _
  · change s.card ≤ C.card * k + rows.card * k
    rw [count_id, Finset.sum_mul, sum_id]
    rw [show rows.card * k = ∑ _y ∈ rows, k by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    have hp := Nat.mod_lt (cols y).card hk
    have hc := Nat.div_add_mod (cols y).card k
    rw [Nat.mul_comm k] at hc
    omega

end EndpointRows
end Green88
