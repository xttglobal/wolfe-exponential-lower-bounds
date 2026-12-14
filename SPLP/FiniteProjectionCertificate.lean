/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite arithmetic evidence for an affine projection. No minimization,
matrix inverse, independence, or positive-coefficient premise is hidden here. -/
structure FiniteProjectionCertificate (p : ι → E) (A : Finset ι) (z : ι → ℝ) : Prop where
  sum_one : ∑ i ∈ A, z i = 1
  stationary : ∀ i ∈ A,
    inner ℝ (p i) (weightedPoint p A z) = ‖weightedPoint p A z‖ ^ 2

theorem FiniteProjectionCertificate.affine_inner {p : ι → E} {A : Finset ι} {z : ι → ℝ}
    (h : FiniteProjectionCertificate p A z) {v : E}
    (hv : v ∈ affineSpan ℝ (maintainedSet p A)) :
    inner ℝ v (weightedPoint p A z) = ‖weightedPoint p A z‖ ^ 2 := by
  apply affineSpan_induction
    (p := fun v => inner ℝ v (weightedPoint p A z) = ‖weightedPoint p A z‖ ^ 2) hv
  · rintro _ ⟨i, hi, rfl⟩
    exact h.stationary i hi
  · intro c x y z hx hy hz
    simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, inner_smul_left,
      inner_sub_left, hx, hy, hz, sub_self, mul_zero, zero_add]

theorem FiniteProjectionCertificate.projection {p : ι → E} {A : Finset ι} {z : ι → ℝ}
    (h : FiniteProjectionCertificate p A z) : AffineProjectionOn p A z := by
  refine ⟨h.sum_one, fun v hv => ?_⟩
  have hn := norm_sq_add_distance_le (h.affine_inner hv).ge
  nlinarith [sq_nonneg ‖v - weightedPoint p A z‖, norm_nonneg v,
    norm_nonneg (weightedPoint p A z)]

theorem FiniteProjectionCertificate.unique_point {p : ι → E} {A : Finset ι} {z : ι → ℝ}
    (h : FiniteProjectionCertificate p A z) {v : E}
    (hv : v ∈ affineSpan ℝ (maintainedSet p A)) (hn : ‖v‖ ≤ ‖weightedPoint p A z‖) :
    v = weightedPoint p A z := by
  have hd := norm_sq_add_distance_le (h.affine_inner hv).ge
  have hz : ‖v - weightedPoint p A z‖ = 0 := by
    nlinarith [norm_nonneg v, norm_nonneg (weightedPoint p A z),
      norm_nonneg (v - weightedPoint p A z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem FiniteProjectionCertificate.coefficients {p : ι → E} (hp : AffineIndependent ℝ p)
    {A : Finset ι} {z u : ι → ℝ} (h : FiniteProjectionCertificate p A z)
    (hu : AffineProjectionOn p A u) : ∀ i ∈ A, u i = z i :=
  projection_weights_eq hp hu h.sum_one (fun _ hv hn => h.unique_point hv hn)

/-- A feasible boundary point with a descending zero coordinate is the
maximal feasible segment step. Only finite inequalities are checked. -/
theorem maximalFeasibleStep_of_boundary {A : Finset ι} {w z : ι → ℝ} {θ : ℝ} {a : ι}
    (ha : a ∈ A) (hdesc : z a < w a) (hzero : mixWeights w z θ a = 0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hfeas : ∀ i ∈ A, 0 ≤ mixWeights w z θ i) :
    MaximalFeasibleStep A w z θ := by
  refine ⟨hθ0, hθ1, hfeas, ?_⟩
  intro t _ _ ht
  have hh := ht a ha
  dsimp only [mixWeights] at hh hzero
  have hd : 0 < w a - z a := sub_pos.mpr hdesc
  nlinarith

end
end SPLP
