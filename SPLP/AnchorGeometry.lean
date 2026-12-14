/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSExecution
import SPLP.AffineResidual

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- The literal anchor construction in the manuscript. -/
def vertices (p : κ → E) (b : E) (R : ℝ) : Option κ → E
  | none => -b
  | some i => R • p i - b

def support (A : Finset κ) : Finset (Option κ) := insert none (A.image some)

def weights (R : ℝ) (A : Finset κ) (w : κ → ℝ) : Option κ → ℝ
  | none => 1 - (∑ i ∈ A, w i) / R
  | some i => w i / R

@[simp] theorem none_mem (A : Finset κ) : none ∈ support A := by simp [support]
@[simp] theorem some_mem (A : Finset κ) (i : κ) : some i ∈ support A ↔ i ∈ A := by
  simp [support]

theorem sum_support {M : Type} [AddCommMonoid M] (A : Finset κ) (f : Option κ → M) :
    (∑ i ∈ support A, f i) = f none + ∑ i ∈ A, f (some i) := by
  simp [support, Finset.sum_image]

theorem weights_sum (R : ℝ) (A : Finset κ) (w : κ → ℝ) :
    ∑ i ∈ support A, weights R A w i = 1 := by
  rw [sum_support]
  simp only [weights, ← Finset.sum_div]
  ring

/-- No feasibility assumption is used in the coefficient map: it applies
also to every unconstrained subset projection. -/
theorem weightedPoint_eq (p : κ → E) (b : E) {R : ℝ} (hR : R ≠ 0)
    (A : Finset κ) (w : κ → ℝ) :
    weightedPoint (vertices p b R) (support A) (weights R A w) = weightedPoint p A w - b := by
  rw [weightedPoint, sum_support]
  simp only [weights, vertices, smul_sub, smul_neg, smul_smul, div_mul_cancel₀ _ hR,
    Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div, sub_smul, one_smul]
  unfold weightedPoint
  abel

/-- Arbitrary sum-one anchor coefficients also recover NNLS coefficients;
this prevents restricting the affine projection problem to chosen witnesses. -/
theorem weightedPoint_pullback (p : κ → E) (b : E) (R : ℝ)
    (A : Finset κ) (u : Option κ → ℝ) (hs : ∑ i ∈ support A, u i = 1) :
    weightedPoint (vertices p b R) (support A) u =
      weightedPoint p A (fun i => R * u (some i)) - b := by
  rw [sum_support] at hs
  rw [weightedPoint, sum_support]
  simp only [vertices, smul_sub, smul_neg, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  have he : u none = 1 - ∑ i ∈ A, u (some i) := by linarith
  rw [he, sub_smul, one_smul]
  simp only [weightedPoint, mul_comm R]
  abel

theorem normal_on {p : κ → E} {b : E} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) :
    ∀ i ∈ A, inner ℝ (p i) (weightedPoint p A w - b) = 0 := by
  have hn := Encoding.leastSquares_normal (fun i : A => p i.val) b
    (fun i : A => w i.val) hw.restrict
  intro i hi
  have hh := congrFun hn ⟨i, hi⟩
  change (∑ j : A, inner ℝ (p i) (p j.val) * w j.val) = inner ℝ (p i) b at hh
  rw [Finset.sum_coe_sort A (fun j => inner ℝ (p i) (p j) * w j)] at hh
  simp only [inner_sub_right, weightedPoint, inner_sum, inner_smul_right]
  simp only [mul_comm] at hh
  exact sub_eq_zero.mpr hh

theorem anchor_price {p : κ → E} {b : E} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) :
    inner ℝ (-b) (weightedPoint p A w - b) = ‖weightedPoint p A w - b‖ ^ 2 := by
  have hn := normal_on hw
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [sub_eq_add_neg]
  rw [inner_add_left]
  have hzero : inner ℝ (weightedPoint p A w) (weightedPoint p A w - b) = 0 := by
    conv_lhs => lhs; unfold weightedPoint
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [real_inner_smul_left, hn i hi, mul_zero]
  rw [hzero, zero_add]

theorem vertex_price {p : κ → E} {b : E} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) (R : ℝ) (i : κ) :
    inner ℝ (vertices p b R (some i)) (weightedPoint p A w - b) -
      ‖weightedPoint p A w - b‖ ^ 2 = R * nnlsGradient p b A w i := by
  have ha := anchor_price hw
  simp only [vertices, inner_sub_left, real_inner_smul_left, nnlsGradient]
  rw [inner_neg_left] at ha
  linarith

theorem projection_forward {p : κ → E} {b : E} {R : ℝ} (hR : R ≠ 0)
    {A : Finset κ} {w : κ → ℝ} (hw : LeastSquaresProjectionOn p b A w) :
    AffineProjectionOn (vertices p b R) (support A) (weights R A w) := by
  refine ⟨weights_sum R A w, ?_⟩
  rw [weightedPoint_eq p b hR]
  let y := weightedPoint p A w - b
  have hv : ∀ i ∈ support A, inner ℝ (vertices p b R i) y = ‖y‖ ^ 2 := by
    intro i hi
    cases i with
    | none => exact anchor_price hw
    | some i =>
      have hn := normal_on hw i ((some_mem A i).mp hi)
      have hh := vertex_price hw R i
      change nnlsGradient p b A w i = 0 at hn
      rw [hn, mul_zero] at hh
      exact sub_eq_zero.mp hh
  have hspan : ∀ v ∈ affineSpan ℝ (maintainedSet (vertices p b R) (support A)),
      inner ℝ v y = ‖y‖ ^ 2 := by
    intro v hv'
    apply affineSpan_induction (p := fun v => inner ℝ v y = ‖y‖ ^ 2) hv'
    · rintro v ⟨i, hi, rfl⟩
      exact hv i hi
    · intro r v x z hv hx hz
      simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, inner_smul_left,
        inner_sub_left, hv, hx, hz, sub_self, mul_zero, zero_add]
  intro v hv'
  have hh := norm_sq_add_distance_le (hspan v hv').ge
  change ‖y‖ ≤ ‖v‖
  nlinarith [sq_nonneg ‖v-y‖, norm_nonneg v, norm_nonneg y]

theorem projection_pullback {p : κ → E} {b : E} {R : ℝ} (hR : R ≠ 0)
    {A : Finset κ} {u : Option κ → ℝ}
    (hu : AffineProjectionOn (vertices p b R) (support A) u) :
    LeastSquaresProjectionOn p b A (fun i => R * u (some i)) := by
  intro w
  have hh := hu.2 _ (weightedPoint_mem_affineSpan (p := vertices p b R) (weights_sum R A w))
  rwa [weightedPoint_eq p b hR, weightedPoint_pullback p b R A u hu.1] at hh

theorem projection_iff {p : κ → E} {b : E} {R : ℝ} (hR : R ≠ 0)
    (A : Finset κ) (w : κ → ℝ) :
    AffineProjectionOn (vertices p b R) (support A) (weights R A w) ↔
      LeastSquaresProjectionOn p b A w := by
  refine ⟨fun h => ?_, projection_forward hR⟩
  have hh := projection_pullback hR h
  simpa only [weights, mul_div_cancel₀ _ hR] using hh

end
end SPLP.Anchor
