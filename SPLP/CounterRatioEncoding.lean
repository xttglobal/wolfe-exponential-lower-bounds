/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCorrection

namespace SPLP.Counter
noncomputable section

/-- Empty tails remove the entire kappa-dependent projection factor. -/
theorem correctionRatio_empty_tail (c : ℝ) (b m : ℕ) (r : Fin (b+1))
    (ht : (bitSet b m).filter (fun β => r.val+1 < β) = ∅) :
    correctionRatio c b m r = (widths c b r * insertionWeight c b m)⁻¹ := by
  simp only [correctionRatio, zeroCoefficient, coefficientTail, projectedZero,
    ht, reciprocalSum, reciprocalSqSum, Finset.sum_empty, mul_zero, add_zero,
    sub_zero, sub_sub_cancel, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Splitting the reciprocal sums at the tested zero bit cancels the
full projection denominator. Only the prefix square sum remains below. -/
theorem ratio_split_identity (D Q d a b t u : ℝ)
    (hQ : Q ≠ 0) (hH : 1+Q*(b+u) ≠ 0)
    (hJ : D-Q*(a+t) ≠ 0) (hK : 1+Q*b ≠ 0) :
    ((d⁻¹-t) - (D-Q*(a+t))/(1+Q*(b+u))*u) /
      (D/Q-(a+t) - (D-Q*(a+t))/(1+Q*(b+u))*u) =
    Q * ((d⁻¹-t)*(1+Q*b) + (Q*d⁻¹-D+Q*a)*u) /
      ((D-Q*(a+t))*(1+Q*b)) := by
  have hden : D/Q-(a+t) - (D-Q*(a+t))/(1+Q*(b+u))*u =
      (D-Q*(a+t))*(1+Q*b)/(Q*(1+Q*(b+u))) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

/-- The elementary monotonicity behind the small case-cover bounds.
Adding a prefix bit decreases the cleared denominator factor. -/
theorem ratio_denominator_step {J K Q x y : ℝ}
    (hQ : 0 ≤ Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : J*y ≤ K*x) :
    (J-Q*x)*(K+Q*y) ≤ J*K := by
  have hsign : J*y-K*x-Q*x*y ≤ 0 := by
    have := mul_nonneg (mul_nonneg hQ hx) hy
    linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos hQ hsign
  nlinarith only [hprod]

def ratioDenominatorFactor (c D Q : ℝ) (P T : Finset ℕ) : ℝ :=
  (D-Q*(reciprocalSum c P+reciprocalSum c T)) * (1+Q*reciprocalSqSum c P)

theorem ratioDenominatorFactor_insert_prefix {c D Q : ℝ}
    (hc : 0 ≤ c) (hQ : 0 ≤ Q) (P T : Finset ℕ) {j : ℕ}
    (hj : j ∉ P) (hD : D ≤ width c j) :
    ratioDenominatorFactor c D Q (insert j P) T ≤ ratioDenominatorFactor c D Q P T := by
  have hd := width_pos hc j
  have hP := reciprocalSum_nonneg hc P
  have hT := reciprocalSum_nonneg hc T
  have hB := reciprocalSqSum_nonneg c P
  have hJ : D-Q*(reciprocalSum c P+reciprocalSum c T) ≤ width c j := by
    have := mul_nonneg hQ (add_nonneg hP hT)
    linarith
  have hK : 1 ≤ 1+Q*reciprocalSqSum c P := by
    have := mul_nonneg hQ hB
    linarith
  have hxy :
      (D-Q*(reciprocalSum c P+reciprocalSum c T))*((width c j)^2)⁻¹ ≤
      (1+Q*reciprocalSqSum c P)*(width c j)⁻¹ := by
    calc
      _ ≤ width c j * ((width c j)^2)⁻¹ :=
        mul_le_mul_of_nonneg_right hJ (inv_nonneg.mpr (sq_nonneg _))
      _ = (width c j)⁻¹ := by field_simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr hd.le)
  have h := ratio_denominator_step hQ (inv_nonneg.mpr hd.le)
    (inv_nonneg.mpr (sq_nonneg (width c j))) hxy
  unfold ratioDenominatorFactor reciprocalSum reciprocalSqSum at *
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  convert! h using 1 <;> ring

theorem ratioDenominatorFactor_insert_tail {c D Q : ℝ}
    (hc : 0 ≤ c) (hQ : 0 ≤ Q) (P T : Finset ℕ) {j : ℕ} (hj : j ∉ T) :
    ratioDenominatorFactor c D Q P (insert j T) ≤ ratioDenominatorFactor c D Q P T := by
  have hi : 0 ≤ (width c j)⁻¹ := inv_nonneg.mpr (width_pos hc j).le
  have hB := reciprocalSqSum_nonneg c P
  have hK : 0 ≤ 1+Q*reciprocalSqSum c P := by positivity
  have hle : D-Q*(reciprocalSum c P+((width c j)⁻¹+reciprocalSum c T)) ≤
      D-Q*(reciprocalSum c P+reciprocalSum c T) := by
    nlinarith [mul_nonneg hQ hi]
  have h := mul_le_mul_of_nonneg_right hle hK
  simpa only [ratioDenominatorFactor, reciprocalSum, Finset.sum_insert hj] using h

end
end SPLP.Counter
