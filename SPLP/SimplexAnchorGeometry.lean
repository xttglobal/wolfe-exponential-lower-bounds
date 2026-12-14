/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAnchorInput

namespace SPLP.Simplex
noncomputable section

theorem anchorMinorBound_one_le (k : ℕ) : 1 ≤ anchorMinorBound k := by
  have hh : (1 : ℝ) ≤ anchorHeight k := by exact_mod_cast anchorHeight_one_le k
  have hn : (1 : ℝ) ≤ 3*k+2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hf : (1 : ℝ) ≤ (3*k+1).factorial := by exact_mod_cast Nat.factorial_pos (3*k+1)
  have hb : (1 : ℝ) ≤ (3*k+2)*(anchorHeight k : ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hh)
  exact one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hb)

theorem anchorRadius_weight_gt_two (k : ℕ) (i : Coord k) :
    2 < anchorRadius k * nnlsWeight k i := by
  have hm := anchorMinWeight_pos k
  have hb := anchorMinorBound_one_le k
  have hn : (1 : ℝ) ≤ 3*k+1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hnB : (1 : ℝ) ≤ (3*k+1)*anchorMinorBound k := one_le_mul_of_one_le_of_one_le hn hb
  have he : anchorRadius k * anchorMinWeight k =
      2 * (anchorMinWeight k + (3*k+1) * anchorMinorBound k) := by
    unfold anchorRadius anchorCoefficientBound
    field_simp
  have hlarge : 2 < anchorRadius k * anchorMinWeight k := by rw [he]; linarith
  exact hlarge.trans_le (mul_le_mul_of_nonneg_left (anchorMinWeight_le k i) (anchorRadius_pos k).le)

theorem nnlsColumns_independent (k : ℕ) : LinearIndependent ℝ (nnlsColumns k) := by
  have h := (Lift.columns_independent (vertices k) (vertices_linearIndependent k).affineIndependent).units_smul
    (fun i => Units.mk0 (nnlsWeight k i) (nnlsWeight_pos k i).ne')
  exact h

theorem wolfeVertices_affineIndependent (k : ℕ) : AffineIndependent ℝ (wolfeVertices k) :=
  Anchor.affineIndependent (nnlsColumns_independent k) Lift.target (anchorRadius_pos k).ne'

theorem nnlsColumns_target (k : ℕ) (i : Coord k) :
    inner ℝ (nnlsColumns k i) Lift.target = nnlsWeight k i := by
  simp only [nnlsColumns,Diagonal.columns,Function.comp_apply,real_inner_smul_left,
    Lift.column,Lift.target,Lift.attach_inner,inner_zero_right,mul_one,zero_add]

theorem nnlsColumns_norm_lower (k : ℕ) (i : Coord k) :
    (nnlsWeight k i)^2 ≤ ‖nnlsColumns k i‖^2 := by
  simp only [nnlsColumns,Diagonal.columns,Function.comp_apply,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Lift.column,Lift.attach_norm_sq,one_pow]
  have h := mul_nonneg (sq_nonneg (nnlsWeight k i)) (sq_nonneg ‖vertices k i‖)
  nlinarith

/-- The printed anchor is the unique minimum-norm input vertex, at every
level including zero. -/
theorem wolfe_anchor_unique_initial (k : ℕ) (i : Option (Coord k)) (hi : i ≠ none) :
    ‖wolfeVertices k none‖ < ‖wolfeVertices k i‖ := by
  cases i with
  | none => exact (hi rfl).elim
  | some i =>
    exact Anchor.initial_vertex (nnlsWeight k) (nnlsColumns_norm_lower k)
      (nnlsColumns_target k) (anchorRadius_weight_gt_two k) i

/-- Every NNLS correction on the literal input gives a legal Wolfe
correction with identical projections and deletions after adding the anchor. -/
theorem anchor_correction_forward (k : ℕ) {A B : Finset (Coord k)}
    {w u : Coord k → ℝ} {path : List (Finset (Coord k))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) A w B u path)
    (hw : ∀ i ∈ A, |w i| ≤ anchorCoefficientBound k) :
    CorrectionPath (AffineProjectionOn (wolfeVertices k)) (Anchor.support A)
      (Anchor.weights (anchorRadius k) A w) (Anchor.support B)
      (Anchor.weights (anchorRadius k) B u) (path.map Anchor.support) :=
  Anchor.correction_forward (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
    (anchor_projection_bound k) run hw

/-- Conversely every actual Wolfe correction from a bounded warm point
retains the anchor and is an actual NNLS correction, under either permitted
zero-deletion convention. The output and the entire minor path are recovered. -/
theorem anchor_correction_pullback (k : ℕ) {X Y : Finset (Option (Coord k))}
    {W U : Option (Coord k) → ℝ} {path : List (Finset (Option (Coord k)))}
    (run : CorrectionPath (AffineProjectionOn (wolfeVertices k)) X W Y U path)
    (A : Finset (Coord k)) (w : Coord k → ℝ) (hX : X = Anchor.support A)
    (hW : ∀ i ∈ X, W i = Anchor.weights (anchorRadius k) A w i)
    (hw : ∀ i ∈ A, |w i| ≤ anchorCoefficientBound k) :
    ∃ B u oldPath, Y = Anchor.support B ∧ U = Anchor.weights (anchorRadius k) B u ∧
      path = oldPath.map Anchor.support ∧
      CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) A w B u oldPath :=
  Anchor.correction_pullback (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
    (anchor_projection_bound k) run A w hX hW hw

end
end SPLP.Simplex
