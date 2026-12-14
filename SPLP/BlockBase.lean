/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockGeometry

/-! The base polytope of a direct sum of two-element functions, with the
literal subset-inequality definition of a base polytope. -/

namespace SPLP
noncomputable section

/-- The defining equality and every subset inequality of a base polytope. -/
def basePolytope {α : Type} [Fintype α] (f : Finset α → ℝ) : Set (EuclideanSpace ℝ α) :=
  {x | (∑ i, x i) = f Finset.univ ∧ ∀ S : Finset α, (∑ i ∈ S, x i) ≤ f S}

namespace Block
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Contribution of one normalized two-element function. -/
def value (A B σ : ι → ℝ) (S : Finset (ι ⊕ ι)) (j : ι) : ℝ :=
  if Sum.inl j ∈ S then (if Sum.inr j ∈ S then σ j else A j)
  else if Sum.inr j ∈ S then B j else 0

def setFunction (A B σ : ι → ℝ) (S : Finset (ι ⊕ ι)) : ℝ := ∑ j, value A B σ S j

@[simp] theorem setFunction_empty (A B σ : ι → ℝ) : setFunction A B σ ∅ = 0 := by
  simp [setFunction, value]

@[simp] theorem setFunction_univ (A B σ : ι → ℝ) : setFunction A B σ Finset.univ = ∑ j, σ j := by
  simp [setFunction, value]

@[simp] theorem setFunction_singleton_inl (A B σ : ι → ℝ) (j : ι) :
    setFunction A B σ {Sum.inl j} = A j := by
  simp [setFunction, value]

@[simp] theorem setFunction_singleton_inr (A B σ : ι → ℝ) (j : ι) :
    setFunction A B σ {Sum.inr j} = B j := by
  simp [setFunction, value]

@[simp] theorem setFunction_pair (A B σ : ι → ℝ) (j : ι) :
    setFunction A B σ {Sum.inl j, Sum.inr j} = σ j := by
  unfold setFunction
  rw [Finset.sum_eq_single j]
  · simp [value]
  · intro k _ hk
    simp [value, hk]
  · simp

/-- Subset sums split into the contributions of the disjoint pairs. -/
theorem sum_pairs (x : EuclideanSpace ℝ (ι ⊕ ι)) (S : Finset (ι ⊕ ι)) :
    (∑ i ∈ S, x i) = ∑ j, ((if Sum.inl j ∈ S then x (.inl j) else 0) +
      (if Sum.inr j ∈ S then x (.inr j) else 0)) := by
  have h : (∑ i, if i ∈ S then x i else 0) = ∑ i ∈ S, x i := by simp
  rw [← h, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- Literal product characterization, without assuming base-polytope equality. -/
theorem mem_basePolytope_iff (A B σ : ι → ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    x ∈ basePolytope (setFunction A B σ) ↔
      ∀ j, x (.inl j) + x (.inr j) = σ j ∧ x (.inl j) ≤ A j ∧ x (.inr j) ≤ B j := by
  constructor
  · rintro ⟨htotal, hsubset⟩
    have hpair (j : ι) : x (.inl j) + x (.inr j) ≤ σ j := by
      simpa using hsubset {Sum.inl j, Sum.inr j}
    have hsum : ∑ j, (σ j - (x (.inl j) + x (.inr j))) = 0 := by
      simp only [setFunction_univ, Fintype.sum_sum_type] at htotal
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith
    have hzero (j : ι) : σ j - (x (.inl j) + x (.inr j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hpair i))).mp hsum j (Finset.mem_univ _)
    intro j
    refine ⟨by linarith [hzero j], ?_, ?_⟩
    · simpa using hsubset {Sum.inl j}
    · simpa using hsubset {Sum.inr j}
  · intro hx
    constructor
    · simp only [setFunction_univ, Fintype.sum_sum_type]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => (hx j).1)
    · intro S
      rw [sum_pairs]
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨heq, ha, hb⟩ := hx j
      unfold value
      split_ifs <;> simp_all

/-- The exact box in the block-reduction lemma, including arbitrary totals. -/
def coordinateBox (A B σ : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {s | ∀ j, σ j / 2 - B j ≤ s j ∧ s j ≤ A j - σ j / 2}

theorem basePolytope_eq_image (A B σ : ι → ℝ) :
    basePolytope (setFunction A B σ) = embedding σ '' coordinateBox A B σ := by
  ext x
  rw [mem_basePolytope_iff]
  constructor
  · intro hx
    have hrange : x ∈ Set.range (embedding σ) := by
      rw [range_embedding]
      exact fun j => (hx j).1
    obtain ⟨s, rfl⟩ := hrange
    refine ⟨s, ?_, rfl⟩
    intro j
    have hj := hx j
    simp only [embedding_inl, embedding_inr] at hj
    constructor <;> linarith [hj.2.1, hj.2.2]
  · rintro ⟨s, hs, rfl⟩ j
    simp only [embedding_inl, embedding_inr]
    obtain ⟨hl, hu⟩ := hs j
    constructor
    · ring
    · constructor <;> linarith

/-- The direct sum is submodular under exactly the two-element inequalities. -/
theorem setFunction_submodular (A B σ : ι → ℝ) (h : ∀ j, σ j ≤ A j + B j)
    (S T : Finset (ι ⊕ ι)) :
    setFunction A B σ (S ∪ T) + setFunction A B σ (S ∩ T) ≤
      setFunction A B σ S + setFunction A B σ T := by
  unfold setFunction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hj := h j
  by_cases haS : Sum.inl j ∈ S <;> by_cases hbS : Sum.inr j ∈ S <;>
    by_cases haT : Sum.inl j ∈ T <;> by_cases hbT : Sum.inr j ∈ T <;>
    simp [value, haS, hbS, haT, hbT] <;> linarith

end Block
end
end SPLP
