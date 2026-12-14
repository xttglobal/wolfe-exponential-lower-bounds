/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarProjection

namespace SPLP.Lift
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def attach (x : EuclideanSpace ℝ ι) (a : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun i => i.elim a x)

def column (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Option ι) := attach x 1

def target : EuclideanSpace ℝ (Option ι) := attach 0 1

omit [Fintype κ] in
theorem attach_inner (x y : EuclideanSpace ℝ ι) (a b : ℝ) :
    inner ℝ (attach x a) (attach y b) = inner ℝ x y + a * b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option, attach]
  change b * a + (∑ i, y i * x i) = (∑ i, y i * x i) + a * b
  ring

omit [Fintype κ] in
theorem attach_norm_sq (x : EuclideanSpace ℝ ι) (a : ℝ) :
    ‖attach x a‖ ^ 2 = ‖x‖ ^ 2 + a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, attach_inner, real_inner_self_eq_norm_sq]
  ring

omit [Fintype ι] in
theorem column_combination (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ) :
    (∑ i, w i • column (p i)) = attach (∑ i, w i • p i) (∑ i, w i) := by
  ext j
  cases j <;> simp [column, attach, WithLp.ofLp_sum, Finset.sum_apply]

/-- The lifted columns are independent under affine independence, including
terminal corrals whose unlifted Gram matrix is singular. -/
theorem columns_independent (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p) :
    LinearIndependent ℝ (column ∘ p) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have h : attach (∑ j, w j • p j) (∑ j, w j) = 0 := by
    rw [← column_combination]
    exact hw
  have hs : ∑ j, w j = 0 := congrArg (fun v : EuclideanSpace ℝ (Option ι) => v none) h
  have hv : (∑ j, w j • p j) = 0 := by
    ext j
    exact congrArg (fun v : EuclideanSpace ℝ (Option ι) => v (some j)) h
  exact hp.eq_zero_of_sum_eq_zero hs hv i (Finset.mem_univ _)

def scale (y : EuclideanSpace ℝ ι) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

def spanPoint (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Option ι) := attach (scale y • y) (scale y)

def residual (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Option ι) :=
  attach (scale y • y) (-(‖y‖ ^ 2) * scale y)

omit [Fintype κ] in
theorem scale_pos (y : EuclideanSpace ℝ ι) : 0 < scale y := inv_pos.mpr (by positivity)

omit [Fintype κ] in
theorem scale_identity (y : EuclideanSpace ℝ ι) : scale y * (1 + ‖y‖ ^ 2) = 1 :=
  inv_mul_cancel₀ (ne_of_gt (by positivity))

omit [Fintype κ] in
theorem spanPoint_sub_target (y : EuclideanSpace ℝ ι) : spanPoint y - target = residual y := by
  ext j
  cases j with
  | none =>
    change scale y - 1 = -(‖y‖ ^ 2) * scale y
    nlinarith [scale_identity y]
  | some j => simp [spanPoint, target, residual, attach]

theorem scaled_combination (p : κ → EuclideanSpace ℝ ι) (w : κ → ℝ)
    (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι} (hw : ∑ i, w i • p i = y) :
    (∑ i, (scale y * w i) • column (p i)) = spanPoint y := by
  rw [column_combination, ← Finset.mul_sum, hs, mul_one]
  simp only [mul_smul, ← Finset.smul_sum, hw, spanPoint]

omit [Fintype κ] in
theorem column_residual (v y : EuclideanSpace ℝ ι) :
    inner ℝ (column v) (residual y) = scale y * (inner ℝ v y - ‖y‖ ^ 2) := by
  rw [column, residual, attach_inner, inner_smul_right]
  ring

omit [Fintype κ] in
theorem residual_norm_sq (y : EuclideanSpace ℝ ι) :
    ‖residual y‖ ^ 2 = ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
  rw [residual, attach_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, scale]
  have hd : 1 + ‖y‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp

/-- The affine minimizer gives the unique lifted least-squares point.
The coefficients are divided by `1 + ||y||^2`; they are not the original
affine coefficients. No unlifted linear independence is required. -/
theorem affine_minimum_lifts [DecidableEq κ] (p : κ → EuclideanSpace ℝ ι)
    (w : κ → ℝ) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hw : ∑ i, w i • p i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖) :
    (∑ i, (scale y * w i) • column (p i)) = spanPoint y ∧
    (∀ u : κ → ℝ, ‖residual y‖ ≤ ‖(∑ i, u i • column (p i)) - target‖) ∧
    (∀ u : κ → ℝ, ‖(∑ i, u i • column (p i)) - target‖ ≤ ‖residual y‖ →
      (∑ i, u i • column (p i)) = spanPoint y) := by
  have hy : y ∈ affineSpan ℝ (Set.range p) := by
    rw [← hw]
    simpa only [weightedPoint, maintainedSet_univ] using
      weightedPoint_mem_affineSpan (p := p) (A := Finset.univ) hs
  have hn := affine_minimum_inner (affineSpan ℝ (Set.range p)) hy hmin
  have hnormal (i : κ) : inner ℝ (column (p i)) (residual y) = 0 := by
    rw [column_residual, hn _ (mem_affineSpan ℝ (Set.mem_range_self i)), sub_self, mul_zero]
  have htarget : inner ℝ (target : EuclideanSpace ℝ (Option ι)) (residual y) =
      -(‖residual y‖ ^ 2) := by
    rw [target, residual, attach_inner, inner_zero_left]
    rw [← residual, residual_norm_sq]
    simp [scale, div_eq_mul_inv]
  have hcert (u : κ → ℝ) : ‖residual y‖ ^ 2 ≤
      inner ℝ ((∑ i, u i • column (p i)) - target) (residual y) := by
    rw [inner_sub_left, sum_inner]
    simp only [real_inner_smul_left, hnormal, mul_zero, Finset.sum_const_zero, htarget]
    linarith
  refine ⟨scaled_combination p w hs hw, ?_, ?_⟩
  · intro u
    have h := norm_sq_add_distance_le (hcert u)
    nlinarith [sq_nonneg ‖(∑ i, u i • column (p i)) - target - residual y‖,
      norm_nonneg (residual y), norm_nonneg ((∑ i, u i • column (p i)) - target)]
  · intro u hu
    have h := norm_sq_add_distance_le (hcert u)
    have heq : (∑ i, u i • column (p i)) - target = residual y := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg ((∑ i, u i • column (p i)) - target - residual y),
        norm_nonneg (residual y), norm_nonneg ((∑ i, u i • column (p i)) - target)]
    rw [← spanPoint_sub_target] at heq
    exact (sub_left_inj).mp heq

/-- Every least-squares coefficient vector is the scaled affine vector;
normalizing by its positive sum recovers the original affine coefficients. -/
theorem lifted_coefficients_unique [DecidableEq κ] (p : κ → EuclideanSpace ℝ ι)
    (hp : AffineIndependent ℝ p) (w : κ → ℝ) (hs : ∑ i, w i = 1)
    {y : EuclideanSpace ℝ ι} (hw : ∑ i, w i • p i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖)
    (u : κ → ℝ) (hu : ∀ z : κ → ℝ,
      ‖(∑ i, u i • column (p i)) - target‖ ≤ ‖(∑ i, z i • column (p i)) - target‖) :
    u = (fun i => scale y * w i) ∧ (∑ i, u i) = scale y ∧
    0 < ∑ i, u i ∧ (∀ i, u i / (∑ j, u j) = w i) := by
  have h := affine_minimum_lifts p w hs hw hmin
  have hpt : (∑ i, u i • column (p i)) = spanPoint y := by
    apply h.2.2 u
    have hh := hu (fun i => scale y * w i)
    rwa [h.1, spanPoint_sub_target] at hh
  have heq : u = (fun i => scale y * w i) := by
    apply (columns_independent p hp).fintypeLinearCombination_injective
    exact hpt.trans h.1.symm
  have hsum : (∑ i, u i) = scale y := by
    rw [heq, ← Finset.mul_sum, hs, mul_one]
  refine ⟨heq, hsum, hsum ▸ scale_pos y, ?_⟩
  intro i
  rw [heq, ← Finset.mul_sum, hs, mul_one]
  exact mul_div_cancel_left₀ (w i) (scale_pos y).ne'

end
end SPLP.Lift
