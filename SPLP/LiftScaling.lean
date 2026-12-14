/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LiftCorrectionPath
import SPLP.DiagonalCorrection

namespace SPLP.Lift
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem weighted_lifted_point (p : κ → EuclideanSpace ℝ ι) {A : Finset κ} {a : κ → ℝ}
    (hs : ∑ i ∈ A, a i = 1) :
    weightedPoint (column ∘ p) A (Projective.weights (scale (weightedPoint p A a)) a) =
      spanPoint (weightedPoint p A a) := by
  have hsum : (∑ i : A, a i.val) = 1 := by
    have h := hs
    rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
    exact h
  have hp : (∑ i : A, a i.val • p i.val) = weightedPoint p A a := by
    unfold weightedPoint
    conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  have hh := scaled_combination (fun i : A => p i.val) (fun i : A => a i.val) hsum hp
  unfold weightedPoint
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  exact hh

omit [DecidableEq κ] in
theorem scaled_stable_price (p : κ → EuclideanSpace ℝ ι) {A : Finset κ} {a : κ → ℝ}
    (hs : ∑ i ∈ A, a i = 1) (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) (i : κ) :
    inner ℝ (Diagonal.columns ω (column ∘ p) i)
      (weightedPoint (Diagonal.columns ω (column ∘ p)) A
        (Diagonal.weights ω (Projective.weights (scale (weightedPoint p A a)) a)) - target) =
      ω i / (1 + ‖weightedPoint p A a‖ ^ 2) *
        (inner ℝ (p i) (weightedPoint p A a) - ‖weightedPoint p A a‖ ^ 2) := by
  rw [Diagonal.weightedPoint_eq ω hω, weighted_lifted_point p hs, spanPoint_sub_target]
  change inner ℝ (ω i • column (p i)) (residual (weightedPoint p A a)) = _
  rw [real_inner_smul_left, column_residual]
  simp only [scale, div_eq_mul_inv, mul_assoc]

theorem scaled_correction_support_paths_iff (p : κ → EuclideanSpace ℝ ι)
    (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) (A B : Finset κ) (w : κ → ℝ)
    (path : List (Finset κ)) (hsum : ∑ i ∈ A, w i = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ u, CorrectionPath (AffineProjectionOn p) A w B u path) ↔
      ∃ X, CorrectionPath (LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target)
        A (Diagonal.weights ω (Projective.weights ρ w)) B X path := by
  rw [correction_support_paths_iff p A B w path hsum hρ]
  constructor
  · rintro ⟨U, h⟩
    exact ⟨Diagonal.weights ω U, Diagonal.correction_path_scaled hω h⟩
  · rintro ⟨X, h⟩
    refine ⟨Diagonal.weights (fun i => (ω i)⁻¹) X, ?_⟩
    simpa only [Diagonal.columns_inverse ω hω (column ∘ p),
      Diagonal.weights_inverse ω hω (Projective.weights ρ w)] using
      Diagonal.correction_path_scaled (fun i => inv_pos.mpr (hω i)) h

/-- The lift-and-scaling lemma on every maintained subset. Its
projection, residual, normalization, complete correction paths and stable
prices all refer to the actual affine/least-squares optimization problems. -/
theorem lift_and_scaling [Fintype κ] (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p)
    (A : Finset κ) (a : κ → ℝ) (ha : AffineProjectionOn p A a)
    (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) :
    LinearIndependent ℝ (column ∘ p) ∧
    (∀ i, Projective.weights (scale (weightedPoint p A a)) a i = a i / (1 + ‖weightedPoint p A a‖ ^ 2)) ∧
    LeastSquaresProjectionOn (column ∘ p) target A (Projective.weights (scale (weightedPoint p A a)) a) ∧
    weightedPoint (column ∘ p) A (Projective.weights (scale (weightedPoint p A a)) a) - target =
      attach (scale (weightedPoint p A a) • weightedPoint p A a)
        (-‖weightedPoint p A a‖ ^ 2 * scale (weightedPoint p A a)) ∧
    ‖weightedPoint (column ∘ p) A (Projective.weights (scale (weightedPoint p A a)) a) - target‖ ^ 2 =
      ‖weightedPoint p A a‖ ^ 2 / (1 + ‖weightedPoint p A a‖ ^ 2) ∧
    (∑ i ∈ A, Projective.weights (scale (weightedPoint p A a)) a i) = scale (weightedPoint p A a) ∧
    (0 < ∑ i ∈ A, Projective.weights (scale (weightedPoint p A a)) a i) ∧
    (∀ i, Projective.weights (scale (weightedPoint p A a)) a i /
      (∑ j ∈ A, Projective.weights (scale (weightedPoint p A a)) a j) = a i) ∧
    LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target A
      (Diagonal.weights ω (Projective.weights (scale (weightedPoint p A a)) a)) ∧
    (∀ i, inner ℝ (Diagonal.columns ω (column ∘ p) i)
      (weightedPoint (Diagonal.columns ω (column ∘ p)) A
        (Diagonal.weights ω (Projective.weights (scale (weightedPoint p A a)) a)) - target) =
      ω i / (1 + ‖weightedPoint p A a‖ ^ 2) *
        (inner ℝ (p i) (weightedPoint p A a) - ‖weightedPoint p A a‖ ^ 2)) ∧
    (∀ B w path, (∑ i ∈ A, w i = 1) → ∀ ρ : ℝ, 0 < ρ →
      ((∃ u, CorrectionPath (AffineProjectionOn p) A w B u path) ↔
        ∃ U, CorrectionPath (LeastSquaresProjectionOn (column ∘ p) target)
          A (Projective.weights ρ w) B U path)) ∧
    (∀ B w path, (∑ i ∈ A, w i = 1) → ∀ ρ : ℝ, 0 < ρ →
      ((∃ u, CorrectionPath (AffineProjectionOn p) A w B u path) ↔
        ∃ X, CorrectionPath (LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target)
          A (Diagonal.weights ω (Projective.weights ρ w)) B X path)) := by
  have hproj := projection_lifts_on p ha
  have hpoint := weighted_lifted_point p ha.1
  have hsum : (∑ i ∈ A, Projective.weights (scale (weightedPoint p A a)) a i) = scale (weightedPoint p A a) := by
    simp only [Projective.weights, ← Finset.mul_sum, ha.1, mul_one]
  refine ⟨columns_independent p hp, ?_, hproj, ?_, ?_, hsum, (by rw [hsum]; exact scale_pos _), ?_,
    Diagonal.projection_scaled hω hproj, scaled_stable_price p ha.1 ω hω, ?_, ?_⟩
  · intro i
    simp only [Projective.weights, scale, div_eq_mul_inv, mul_comm]
  · rw [hpoint, spanPoint_sub_target]
    rfl
  · rw [hpoint, spanPoint_sub_target, residual_norm_sq]
  · intro i
    rw [hsum]
    exact mul_div_cancel_left₀ _ (scale_pos _).ne'
  · intro B w path hs ρ hρ
    exact correction_support_paths_iff p A B w path hs hρ
  · intro B w path hs ρ hρ
    exact scaled_correction_support_paths_iff p ω hω A B w path hs hρ

end
end SPLP.Lift
