/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineProjectionExistence
import SPLP.AffineLift
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace SPLP.Lift
noncomputable section
open scoped Classical Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The literal G+J system, with J the all-ones matrix. -/
def affineGram (p : κ → EuclideanSpace ℝ ι) : Matrix κ κ ℝ :=
  Matrix.gram ℝ p + Matrix.of (fun _ _ => 1)

omit [Fintype κ] [DecidableEq κ] in
theorem affineGram_eq_lifted (p : κ → EuclideanSpace ℝ ι) :
    affineGram p = Matrix.gram ℝ (column ∘ p) := by
  ext i j
  simp [affineGram, column, attach_inner]

theorem affineGram_det_ne_zero (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p) :
    (affineGram p).det ≠ 0 := by
  rw [affineGram_eq_lifted]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (columns_independent p hp)

theorem affineGram_mulVec (p : κ → EuclideanSpace ℝ ι) (u : κ → ℝ) (i : κ) :
    (affineGram p *ᵥ u) i = inner ℝ (p i) (∑ j, u j • p j) + ∑ j, u j := by
  simp [affineGram, Matrix.mulVec, dotProduct, inner_sum, inner_smul_right,
    Finset.sum_add_distrib, add_mul, mul_add, mul_comm]

/-- A sum-one dependence at the origin makes the unlifted Gram matrix
singular, even though affine independence may still hold. -/
theorem gram_singular_of_origin (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ)
    (hs : ∑ i, w i = 1) (hz : (∑ i, w i • p i) = 0) : (Matrix.gram ℝ p).det = 0 := by
  have hw : w ≠ 0 := by
    intro he
    simp [he] at hs
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w, hw, ?_⟩
  ext i
  have hh := congrArg (fun y => inner ℝ (p i) y) hz
  simpa [Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm] using hh

/-- The lifted normal system has a unique solution with positive sum;
normalizing it gives the actual affine minimum. No solution or projection
certificate is supplied as a premise. -/
theorem affineGram_solution [Nonempty κ] (p : κ → EuclideanSpace ℝ ι)
    (hp : AffineIndependent ℝ p) :
    ∃ u : κ → ℝ, affineGram p *ᵥ u = (fun _ => 1) ∧
      0 < ∑ i, u i ∧ AffineProjectionOn p Finset.univ (fun i => u i / ∑ j, u j) ∧
      ∀ v : κ → ℝ, affineGram p *ᵥ v = (fun _ => 1) → v = u := by
  obtain ⟨w, hw⟩ := affineProjectionOn_exists p Finset.univ Finset.univ_nonempty
  let y := weightedPoint p Finset.univ w
  let u : κ → ℝ := fun i => scale y * w i
  have hs : (∑ i, u i) = scale y := by simp only [u, ← Finset.mul_sum, hw.1, mul_one]
  have hpoint : (∑ i, u i • p i) = scale y • y := by
    simp only [u, mul_smul, ← Finset.smul_sum]
    rfl
  have hnormal := affine_minimum_inner _ (weightedPoint_mem_affineSpan hw.1) hw.2
  have hu : affineGram p *ᵥ u = (fun _ => 1) := by
    funext i
    rw [affineGram_mulVec, hpoint, inner_smul_right, hs]
    have hi := hnormal (p i) (mem_affineSpan ℝ (show p i ∈ maintainedSet p Finset.univ from
      ⟨i, Finset.mem_univ _, rfl⟩))
    change inner ℝ (p i) y = ‖y‖ ^ 2 at hi
    rw [hi]
    nlinarith only [scale_identity y]
  have hnorm : (fun i => u i / ∑ j, u j) = w := by
    funext i
    rw [hs]
    exact mul_div_cancel_left₀ (w i) (scale_pos y).ne'
  refine ⟨u, hu, hs ▸ scale_pos y, hnorm.symm ▸ hw, ?_⟩
  intro v hv
  have hz : affineGram p *ᵥ (v - u) = 0 := by rw [Matrix.mulVec_sub, hv, hu, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (affineGram_det_ne_zero p hp) hz)

end
end SPLP.Lift
