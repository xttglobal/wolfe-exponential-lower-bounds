/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorCorrection

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

omit [DecidableEq κ] in
theorem affineIndependent {p : κ → E} (hp : LinearIndependent ℝ p) (b : E)
    {R : ℝ} (hR : R ≠ 0) : AffineIndependent ℝ (vertices p b R) := by
  have h := hp.units_smul (fun _ => Units.mk0 (-R) (neg_ne_zero.mpr hR))
  change LinearIndependent ℝ (fun i => (-R) • p i) at h
  have hh := Residual.vertices_affineIndependent (-b) h
  convert hh using 1
  funext i
  cases i <;> simp [vertices, Residual.vertices, neg_smul, sub_eq_add_neg, add_comm]

omit [DecidableEq κ] in
/-- Strict minimum-norm initialization on the literal lifted columns. -/
theorem initial_vertex {p : κ → E} {b : E} {R : ℝ} (ω : κ → ℝ)
    (hnorm : ∀ i, (ω i)^2 ≤ ‖p i‖^2) (hinner : ∀ i, inner ℝ (p i) b = ω i)
    (hlarge : ∀ i, 2 < R * ω i) (i : κ) :
    ‖vertices p b R none‖ < ‖vertices p b R (some i)‖ := by
  have hbound := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr (hnorm i))
  have hprod := mul_pos (by linarith [hlarge i] : 0 < R * ω i)
    (sub_pos.mpr (hlarge i))
  have hs : ‖vertices p b R none‖^2 < ‖vertices p b R (some i)‖^2 := by
    simp only [vertices, norm_neg, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, hinner]
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- The full linopt condition is equivalent to the NNLS rule. The anchor
is included among the competitors on the Wolfe side. -/
theorem entering_iff {p : κ → E} {b : E} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) {R : ℝ} (hR : 0 < R) (i : κ) :
    (inner ℝ (vertices p b R (some i)) (weightedPoint p A w-b) < ‖weightedPoint p A w-b‖^2 ∧
      ∀ j : Option κ, inner ℝ (vertices p b R (some i)) (weightedPoint p A w-b) ≤
        inner ℝ (vertices p b R j) (weightedPoint p A w-b)) ↔
    (nnlsGradient p b A w i < 0 ∧ ∀ j, nnlsGradient p b A w i ≤ nnlsGradient p b A w j) := by
  have hi := vertex_price hw R i
  have ha := anchor_price hw
  constructor
  · rintro ⟨hneg,hmin⟩
    have hn : R * nnlsGradient p b A w i < 0 := by linarith
    refine ⟨by nlinarith, ?_⟩
    intro j
    have hj := vertex_price hw R j
    have hh := hmin (some j)
    exact (mul_le_mul_iff_right₀ hR).mp (by linarith : R * nnlsGradient p b A w i ≤ R * nnlsGradient p b A w j)
  · rintro ⟨hneg,hmin⟩
    have hn := mul_neg_of_pos_of_neg hR hneg
    refine ⟨by linarith, ?_⟩
    intro j
    cases j with
    | none => change _ ≤ inner ℝ (-b) _; linarith
    | some j =>
      have hj := vertex_price hw R j
      have hh := mul_le_mul_of_nonneg_left (hmin j) hR.le
      linarith

theorem stopping_iff {p : κ → E} {b : E} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) {R : ℝ} (hR : 0 < R) :
    (∀ j : Option κ, ‖weightedPoint p A w-b‖^2 ≤
      inner ℝ (vertices p b R j) (weightedPoint p A w-b)) ↔
      ∀ i, 0 ≤ nnlsGradient p b A w i := by
  constructor
  · intro h i
    have hi := vertex_price hw R i
    have hh := h (some i)
    exact (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ R * nnlsGradient p b A w i) hR)
  · intro h i
    cases i with
    | none => exact (anchor_price hw).ge
    | some i =>
      have hi := vertex_price hw R i
      have hh := mul_nonneg hR.le (h i)
      linarith

omit [DecidableEq κ] in
theorem empty_projection (p : κ → E) (b : E) (w : κ → ℝ) :
    LeastSquaresProjectionOn p b ∅ w := by
  intro z
  simp [weightedPoint]

end
end SPLP.Anchor
