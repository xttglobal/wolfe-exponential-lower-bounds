/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarGeometry

namespace SPLP
noncomputable section

/-- The normal equation follows from the actual affine minimization problem.
It is not an additional hypothesis imposed on a claimed projection. -/
theorem affine_minimum_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A)
    (hmin : ∀ v ∈ A, ‖y‖ ≤ ‖v‖) : ∀ v ∈ A, inner ℝ v y = ‖y‖ ^ 2 := by
  intro v hv
  let d := v - y
  have hzero : inner ℝ d y = 0 := by
    by_cases hd : d = 0
    · simp [hd]
    have hD : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    let t : ℝ := -inner ℝ d y / ‖d‖ ^ 2
    have hmem : t • d + y ∈ A := A.smul_vsub_vadd_mem t hv hy hy
    have hle := hmin _ hmem
    have hsq : ‖y‖ ^ 2 ≤ ‖t • d + y‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at hsq
    have heq : (t ^ 2 * ‖d‖ ^ 2 + 2 * (t * inner ℝ d y)) * ‖d‖ ^ 2 = -(inner ℝ d y) ^ 2 := by
      dsimp [t]
      field_simp
      ring
    have hp := mul_nonneg (by linarith : 0 ≤ t ^ 2 * ‖d‖ ^ 2 + 2 * (t * inner ℝ d y)) hD.le
    rw [heq] at hp
    nlinarith [sq_nonneg (inner ℝ d y)]
  dsimp [d] at hzero
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hzero
  linarith

namespace Star
variable {ι : Type} [Fintype ι]

/-- All geometric inputs to the rank-one transformation are consequences of
an affine minimum in a subspace containing the all-ones starting point. -/
theorem projection_data (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hu : (ones : EuclideanSpace ℝ ι) ∈ A) {y : EuclideanSpace ℝ ι} (hy : y ∈ A)
    (hmin : ∀ v ∈ A, ‖y‖ ≤ ‖v‖) :
    total y = ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ Fintype.card ι ∧
    ∀ v ∈ A, inner ℝ v y = ‖y‖ ^ 2 := by
  have hn := affine_minimum_inner A hy hmin
  refine ⟨?_, ?_, hn⟩
  · simpa using hn ones hu
  · have h := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg ones)).mpr (hmin ones hu)
    simpa using h

/-- Transformation of the affine minimizer, proved in the actual star
ambient Euclidean space. Membership, optimality, and uniqueness all follow. -/
theorem transformed_affine_minimum (A : AffineSubspace ℝ (EuclideanSpace ℝ ι))
    (hu : (ones : EuclideanSpace ℝ ι) ∈ A) {y : EuclideanSpace ℝ ι} (hy : y ∈ A)
    (hmin : ∀ v ∈ A, ‖y‖ ≤ ‖v‖) :
    embedding (transformedPoint y) ∈ A.map embedding.toAffineMap ∧
    (∀ v ∈ A.map embedding.toAffineMap, ‖embedding (transformedPoint y)‖ ≤ ‖v‖) ∧
    (∀ v ∈ A.map embedding.toAffineMap, ‖v‖ ≤ ‖embedding (transformedPoint y)‖ →
      v = embedding (transformedPoint y)) := by
  obtain ⟨hs, hη, hn⟩ := projection_data A hu hy hmin
  have hpoint : transformedPoint y ∈ A := by
    have h := A.smul_vsub_vadd_mem (factor y) hy hu hu
    convert h using 1
    simp only [transformedPoint, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  have hnormal (v : Space ι) (hv : v ∈ A.map embedding.toAffineMap) :
      inner ℝ v (embedding (transformedPoint y)) = ‖embedding (transformedPoint y)‖ ^ 2 := by
    obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hv
    change inner ℝ (embedding x) (embedding (transformedPoint y)) = _
    rw [residual_transfer hs hη, hn x hx, transformed_norm_sq hs hη]
  refine ⟨AffineSubspace.mem_map.mpr ⟨_, hpoint, rfl⟩, ?_, ?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (hnormal v hv).ge
    nlinarith [sq_nonneg ‖v - embedding (transformedPoint y)‖, norm_nonneg v,
      norm_nonneg (embedding (transformedPoint y))]
  · intro v hv hnorm
    have h := norm_sq_add_distance_le (hnormal v hv).ge
    have heq : ‖v - embedding (transformedPoint y)‖ = 0 := by
      nlinarith [norm_nonneg (v - embedding (transformedPoint y)), norm_nonneg v,
        norm_nonneg (embedding (transformedPoint y))]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)

end Star
end
end SPLP
