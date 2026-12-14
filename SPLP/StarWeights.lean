/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarProjection

namespace SPLP.Star
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The distinguished starting coefficient receives the affine correction;
every other coefficient is multiplied by the common positive factor. -/
def transformedWeights (y : EuclideanSpace ℝ ι) (a : κ) (w : κ → ℝ) (i : κ) : ℝ :=
  factor y * w i + if i = a then 1 - factor y else 0

theorem transformedWeights_sum (y : EuclideanSpace ℝ ι) (a : κ) (w : κ → ℝ)
    (hs : ∑ i, w i = 1) : ∑ i, transformedWeights y a w i = 1 := by
  simp [transformedWeights, Finset.sum_add_distrib, ← Finset.mul_sum, hs]

theorem transformedWeights_combination (y : EuclideanSpace ℝ ι) (a : κ) (w : κ → ℝ)
    (p : κ → EuclideanSpace ℝ ι) (ha : p a = ones)
    (hp : ∑ i, w i • p i = y) :
    ∑ i, transformedWeights y a w i • p i = transformedPoint y := by
  simp only [transformedWeights, add_smul, Finset.sum_add_distrib, mul_smul]
  rw [← Finset.smul_sum, hp]
  have hsingle : (∑ i, (if i = a then 1 - factor y else 0) • p i) = (1 - factor y) • p a := by
    simp only [ite_smul, zero_smul]
    simp
  rw [hsingle, ha]
  rfl

omit [Fintype κ] in
theorem transformedWeights_at_start (y : EuclideanSpace ℝ ι) (a : κ) (w : κ → ℝ) :
    transformedWeights y a w a = 1 - factor y * (1 - w a) := by
  simp [transformedWeights]
  ring

omit [Fintype κ] in
theorem transformedWeights_away (y : EuclideanSpace ℝ ι) (a : κ) (w : κ → ℝ)
    {i : κ} (hi : i ≠ a) : transformedWeights y a w i = factor y * w i := by
  simp [transformedWeights, hi]

omit [Fintype κ] in
theorem transformedWeights_start_fraction {y : EuclideanSpace ℝ ι}
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) (a : κ) (w : κ → ℝ) :
    transformedWeights y a w a =
      ((Fintype.card ι + 1) * w a - ‖y‖ ^ 2) / (Fintype.card ι + 1 - ‖y‖ ^ 2) := by
  have hd : (Fintype.card ι + 1 : ℝ) - ‖y‖ ^ 2 ≠ 0 := by linarith
  rw [transformedWeights_at_start, factor]
  field_simp
  ring

omit [Fintype κ] in
theorem transformedWeights_start_positive {y : EuclideanSpace ℝ ι}
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) (a : κ) (w : κ → ℝ) :
    0 < transformedWeights y a w a ↔ ‖y‖ ^ 2 < (Fintype.card ι + 1) * w a := by
  rw [transformedWeights_start_fraction hη, div_pos_iff_of_pos_right (by linarith)]
  exact sub_pos

omit [Fintype κ] in
theorem transformedWeights_away_positive {y : EuclideanSpace ℝ ι}
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) (a : κ) (w : κ → ℝ) {i : κ} (hi : i ≠ a) :
    0 < transformedWeights y a w i ↔ 0 < w i := by
  rw [transformedWeights_away _ _ _ hi, mul_pos_iff_of_pos_left (factor_pos hη)]

/-- All coefficients of the actual star affine minimizer are uniquely forced.
This applies to arbitrary affinely independent families containing the start,
including every corral and enlarged family in the counter proof. -/
theorem transformedWeights_unique (p : κ → EuclideanSpace ℝ ι)
    (hind : AffineIndependent ℝ p) (a : κ) (ha : p a = ones) (w : κ → ℝ)
    (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι} (hp : ∑ i, w i • p i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖)
    (z : κ → ℝ) (hzs : ∑ i, z i = 1)
    (hzmin : ∀ v ∈ affineSpan ℝ (Set.range (embedding ∘ p)),
      ‖∑ i, z i • embedding (p i)‖ ≤ ‖v‖) :
    z = transformedWeights y a w := by
  have hy : y ∈ affineSpan ℝ (Set.range p) := by
    rw [← hp]
    simpa only [weightedPoint, maintainedSet_univ] using
      weightedPoint_mem_affineSpan (p := p) (A := Finset.univ) hs
  have hu : (ones : EuclideanSpace ℝ ι) ∈ affineSpan ℝ (Set.range p) := by
    rw [← ha]
    exact mem_affineSpan ℝ (Set.mem_range_self a)
  have hstar := transformed_affine_minimum (affineSpan ℝ (Set.range p)) hu hy hmin
  have hspace : (affineSpan ℝ (Set.range p)).map embedding.toAffineMap =
      affineSpan ℝ (Set.range (embedding ∘ p)) := by
    rw [AffineSubspace.map_span, Set.range_comp]
    rfl
  rw [hspace] at hstar
  have hzmem : (∑ i, z i • embedding (p i)) ∈ affineSpan ℝ (Set.range (embedding ∘ p)) := by
    simpa only [weightedPoint, maintainedSet_univ, Function.comp_apply] using
      weightedPoint_mem_affineSpan (p := embedding ∘ p) (A := Finset.univ) hzs
  have heq := hstar.2.2 _ hzmem (hzmin _ hstar.1)
  have hcombo : (∑ i, transformedWeights y a w i • embedding (p i)) = embedding (transformedPoint y) := by
    have h := congrArg embedding (transformedWeights_combination y a w p ha hp)
    simpa only [map_sum, map_smul] using h
  funext i
  exact (hind.map' embedding.toAffineMap embedding_injective).eq_of_sum_eq_sum
    (hzs.trans (transformedWeights_sum y a w hs).symm) (heq.trans hcombo.symm) i (Finset.mem_univ _)

end
end SPLP.Star
