/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWeightGap

namespace SPLP.Simplex
noncomputable section

/-- Every negative gradient at an actual completed old NNLS projection
strictly exceeds the possible magnitude of a next-level gradient. The
coefficient vector and active subset are arbitrary actual minimizers. -/
theorem weighted_negative_gradient_separation (k : ℕ) (A : Finset (Coord k)) (hA : A.Nonempty)
    (W : Coord k → ℝ) (hW : LeastSquaresProjectionOn (nnlsColumns k) Lift.target A W)
    (i : Coord k) (hi : nnlsGradient (nnlsColumns k) Lift.target A W i<0) :
    nnlsGradient (nnlsColumns k) Lift.target A W i < -2*eta (k+1) := by
  let u : Coord k → ℝ := fun j => nnlsWeight k j*W j
  have he : Diagonal.weights (nnlsWeight k) u=W := by
    funext j
    exact mul_div_cancel_left₀ (W j) (nnlsWeight_pos k j).ne'
  have hu : LeastSquaresProjectionOn (Lift.column ∘ vertices k) Lift.target A u := by
    apply (Diagonal.projection_iff (nnlsWeight_pos k)).mp
    rwa [he]
  have hpoint : weightedPoint (nnlsColumns k) A W=weightedPoint (Lift.column ∘ vertices k) A u := by
    rw [← he]
    exact Diagonal.weightedPoint_eq (nnlsWeight k) (nnlsWeight_pos k) _ A u
  let g := inner ℝ (Lift.column (vertices k i))
    (weightedPoint (Lift.column ∘ vertices k) A u-Lift.target)
  have hg : nnlsGradient (nnlsColumns k) Lift.target A W i=nnlsWeight k i*g := by
    unfold nnlsGradient
    rw [hpoint]
    exact real_inner_smul_left _ _ _
  have hgne : g≠0 := by intro h;rw [hg,h,mul_zero] at hi;exact (lt_irrefl _ hi)
  have hgap := unscaled_projection_gradient_gap k A hA u hu i hgne
  have hb : (2/5:ℝ)*eta k/(2:ℝ)^(64*(k+1)^3) ≤
      |nnlsGradient (nnlsColumns k) Lift.target A W i| := by
    rw [hg,abs_mul,abs_of_pos (nnlsWeight_pos k i),div_eq_mul_inv]
    exact mul_le_mul (nnlsWeight_lower k i) (by simpa only [one_div] using hgap)
      (by positivity) (nnlsWeight_pos k i).le
  rw [abs_of_neg hi] at hb
  have hsep := eta_gradient_separation k
  linarith

end
end SPLP.Simplex
