/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockBase

/-! Literal greedy marginal vectors for arbitrary injective order ranks.
This representation covers every total order of the finite ground set. -/

namespace SPLP
noncomputable section

/-- The elements strictly preceding `i` in the specified finite order. -/
def orderPrefix {α : Type} [Fintype α] (rank : α → ℕ) (i : α) : Finset α :=
  Finset.univ.filter (fun j => rank j < rank i)

/-- Edmonds' marginal vector along the chain defined by an injective rank. -/
def greedyVertex {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (rank : α → ℕ) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun i => f (insert i (orderPrefix rank i)) - f (orderPrefix rank i))

namespace Block
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Inserting `a_j` changes only the `j`-th block summand. -/
theorem marginal_inl (A B σ : ι → ℝ) (S : Finset (ι ⊕ ι)) (j : ι)
    (hj : Sum.inl j ∉ S) :
    setFunction A B σ (insert (Sum.inl j) S) - setFunction A B σ S =
      if Sum.inr j ∈ S then σ j - B j else A j := by
  unfold setFunction
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · by_cases hb : Sum.inr j ∈ S <;> simp [value, hj, hb]
  · intro k _ hk
    simp [value, hk]
  · simp

theorem marginal_inr (A B σ : ι → ℝ) (S : Finset (ι ⊕ ι)) (j : ι)
    (hj : Sum.inr j ∉ S) :
    setFunction A B σ (insert (Sum.inr j) S) - setFunction A B σ S =
      if Sum.inl j ∈ S then σ j - A j else B j := by
  unfold setFunction
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · by_cases ha : Sum.inl j ∈ S <;> simp [value, hj, ha]
  · intro k _ hk
    simp [value, hk]
  · simp

theorem greedy_inl (A B σ : ι → ℝ) (rank : (ι ⊕ ι) → ℕ) (j : ι) :
    greedyVertex (setFunction A B σ) rank (.inl j) =
      if rank (.inr j) < rank (.inl j) then σ j - B j else A j := by
  change setFunction A B σ (insert (Sum.inl j) (orderPrefix rank (.inl j))) -
    setFunction A B σ (orderPrefix rank (.inl j)) = _
  rw [marginal_inl A B σ _ j (by simp [orderPrefix])]
  simp [orderPrefix]

theorem greedy_inr (A B σ : ι → ℝ) (rank : (ι ⊕ ι) → ℕ) (j : ι) :
    greedyVertex (setFunction A B σ) rank (.inr j) =
      if rank (.inl j) < rank (.inr j) then σ j - A j else B j := by
  change setFunction A B σ (insert (Sum.inr j) (orderPrefix rank (.inr j))) -
    setFunction A B σ (orderPrefix rank (.inr j)) = _
  rw [marginal_inr A B σ _ j (by simp [orderPrefix])]
  simp [orderPrefix]

/-- Complete greedy vector, including arbitrary cross-block interleavings. -/
theorem greedy_eq_embedding (A B σ : ι → ℝ) (rank : (ι ⊕ ι) → ℕ)
    (hrank : Function.Injective rank) :
    greedyVertex (setFunction A B σ) rank = embedding σ
      (WithLp.toLp 2 (fun j => if rank (.inr j) < rank (.inl j)
        then σ j / 2 - B j else A j - σ j / 2)) := by
  ext i
  cases i with
  | inl j =>
    rw [greedy_inl, embedding_inl]
    change (if rank (.inr j) < rank (.inl j) then σ j - B j else A j) =
      (if rank (.inr j) < rank (.inl j) then σ j / 2 - B j else A j - σ j / 2) + σ j / 2
    split_ifs <;> ring
  | inr j =>
    have hne : rank (.inl j) ≠ rank (.inr j) := by
      intro h
      have := hrank h
      contradiction
    rw [greedy_inr, embedding_inr]
    change (if rank (.inl j) < rank (.inr j) then σ j - A j else B j) =
      -(if rank (.inr j) < rank (.inl j) then σ j / 2 - B j else A j - σ j / 2) + σ j / 2
    split_ifs <;> first | omega | ring

/-- The sorted rank realizes the usual key `(objective price, fixed tie rank)`. -/
def SortedBy {α : Type} (price : α → ℝ) (tie rank : α → ℕ) : Prop :=
  ∀ i j, rank i < rank j ↔ price i < price j ∨ (price i = price j ∧ tie i < tie j)

omit [Fintype ι] [DecidableEq ι] in
/-- Exact pair comparison for every order-based oracle allowed by the paper. -/
theorem sorted_pair_lower {y : EuclideanSpace ℝ (ι ⊕ ι)} {tie rank : (ι ⊕ ι) → ℕ}
    (hsort : SortedBy y tie rank) (j : ι) (htie : tie (.inr j) < tie (.inl j)) :
    rank (.inr j) < rank (.inl j) ↔ y (.inr j) ≤ y (.inl j) := by
  rw [hsort]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, htie⟩

end Block
end
end SPLP
