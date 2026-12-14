/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeAffineTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Explicit affine geometry of two-element blocks. A block index is `j`,
and the two ground-set elements are `Sum.inl j` and `Sum.inr j`. -/

namespace SPLP.Block
noncomputable section

variable {ι : Type} [Fintype ι]

/-- The zero-sum direction in each disjoint pair. -/
def direction : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun j => x j) (fun j => -x j))
  map_add' x y := by
    ext i
    cases i <;> simp
    ring
  map_smul' a x := by
    ext i
    cases i <;> simp

def center (σ : ι → ℝ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun j => σ j / 2) (fun j => σ j / 2))

/-- Inverse of the manuscript's block-coordinate map `Φ`. -/
def embedding (σ : ι → ℝ) : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  direction.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ ι) (center σ)

@[simp] theorem embedding_inl (σ : ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    embedding σ x (.inl j) = x j + σ j / 2 := rfl

@[simp] theorem embedding_inr (σ : ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    embedding σ x (.inr j) = -x j + σ j / 2 := rfl

/-- The exact constant in the block-reduction inner-product identity. -/
theorem inner_embedding (σ : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (embedding σ x) (embedding σ y) = 2 * inner ℝ x y + ∑ j, σ j ^ 2 / 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    embedding_inl, embedding_inr]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

def transfer (σ : ι → ℝ) : AffineNormTransfer (EuclideanSpace ℝ ι) (EuclideanSpace ℝ (ι ⊕ ι)) where
  map := embedding σ
  scale := 2
  offset := ∑ j, σ j ^ 2 / 2
  scale_pos := by norm_num
  inner_eq := inner_embedding σ

/-- The block equations determine the inverse coordinate representation. -/
theorem range_embedding (σ : ι → ℝ) :
    Set.range (embedding σ) = {x | ∀ j, x (.inl j) + x (.inr j) = σ j} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩ j
    simp only [embedding_inl, embedding_inr]
    ring
  · intro hx
    let s : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => x (.inl j) - σ j / 2)
    refine ⟨s, ?_⟩
    ext i
    cases i with
    | inl j => simp [s]
    | inr j =>
      have hj := hx j
      change -(x (.inl j) - σ j / 2) + σ j / 2 = x (.inr j)
      linarith

end
end SPLP.Block
