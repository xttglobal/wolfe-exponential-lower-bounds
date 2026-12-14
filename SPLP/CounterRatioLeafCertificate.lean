/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioClearing
import SPLP.RatioPolynomialCertificate

namespace SPLP.RatioCertificate
open Counter Encoding
noncomputable section

def integralNumerator (D Q d L M A B C E : ℤ) : ℤ :=
  Q*L*((M-d*C)*(L^2+Q*B)*M + E*((Q-d*D)*L+d*Q*A)*L)

def integralDenominator (D Q d L M A B C : ℤ) : ℤ :=
  d*M*(D*L*M-Q*(A*M+C*L))*(L^2+Q*B)

theorem cancelled_fraction_bound {x : ℝ} (n den content : ℤ) {H : ℕ}
    (hc : 0 < content) (hd : 0 < (content : ℝ)*den) (hH : den ≤ H)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x = ((content : ℝ)*n)/((content : ℝ)*den)) : FractionBound x H := by
  have hcR : (0 : ℝ) < content := by exact_mod_cast hc
  have hdR : (0 : ℝ) < den := (mul_pos_iff_of_pos_left hcR).mp hd
  apply fractionBound_of_int_ratio n den (by exact_mod_cast hdR) hH hx0 hx1
  simpa only [mul_div_mul_left _ _ hcR.ne'] using hx

/-- A leaf checks integer identities and coefficient signs; the analytic
positivity and unit-interval premises are supplied by the actual run. -/
theorem cleared_leaf_bound (D Q d L M A B C E n den content : ℤ) {H : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hM : 0 < M) (hc : 0 < content)
    (hJ : 0 < (D : ℝ)-Q*((A : ℝ)/L+(C : ℝ)/M))
    (hK : 0 < 1+(Q : ℝ)*((B : ℝ)/L^2))
    (hN : integralNumerator D Q d L M A B C E = content*n)
    (hDen : integralDenominator D Q d L M A B C = content*den)
    (hH : den ≤ H)
    (hx0 : 0 ≤ splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2)
      ((C : ℝ)/M) ((E : ℝ)/M^2))
    (hx1 : splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2)
      ((C : ℝ)/M) ((E : ℝ)/M^2) ≤ 1) :
    FractionBound (splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2)
      ((C : ℝ)/M) ((E : ℝ)/M^2)) H := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hnR : clearedRatioNumerator D Q d L M A B C E = (content : ℝ)*n := by
    unfold clearedRatioNumerator
    unfold integralNumerator at hN
    exact_mod_cast hN
  have hdenR : clearedRatioDenominator D Q d L M A B C = (content : ℝ)*den := by
    unfold clearedRatioDenominator
    unfold integralDenominator at hDen
    exact_mod_cast hDen
  have hpos := clearedRatioDenominator_pos hdR hLR hMR hJ hK
  have hJclear : (D : ℝ)*L*M-Q*((A : ℝ)*M+(C : ℝ)*L) ≠ 0 := by
    have heq : (D : ℝ)*L*M-Q*((A : ℝ)*M+(C : ℝ)*L) =
        ((D : ℝ)-Q*((A : ℝ)/L+(C : ℝ)/M))*(L*M) := by field_simp
    rw [heq]
    positivity
  have hKclear : (L : ℝ)^2+Q*B ≠ 0 := by
    have heq : (L : ℝ)^2+Q*B = (1+(Q : ℝ)*((B : ℝ)/L^2))*L^2 := by
      field_simp
    rw [heq]
    positivity
  apply cancelled_fraction_bound n den content hc (by rwa [hdenR] at hpos) hH hx0 hx1
  rw [splitCorrectionRatio_clear _ _ _ _ _ _ _ _ _ hdR.ne' hLR.ne' hMR.ne'
    hJclear hKclear, hnR, hdenR]

/-- An empty tail permits cancellation before any polynomial expansion. -/
theorem empty_leaf_bound (D Q d L A B n den content : ℤ) {H : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hc : 0 < content)
    (hJ : 0 < (D : ℝ)-Q*((A : ℝ)/L))
    (hK : 0 < 1+(Q : ℝ)*((B : ℝ)/L^2))
    (hN : Q*L = content*n) (hDen : d*(D*L-Q*A) = content*den)
    (hH : den ≤ H)
    (hx0 : 0 ≤ splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2) 0 0)
    (hx1 : splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2) 0 0 ≤ 1) :
    FractionBound (splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2) 0 0) H := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hJL : (0 : ℝ) < D*L-Q*A := by
    have heq : (D : ℝ)*L-Q*A = ((D : ℝ)-Q*((A : ℝ)/L))*L := by field_simp
    rw [heq]
    positivity
  have hnR : (Q : ℝ)*L = (content : ℝ)*n := by exact_mod_cast hN
  have hdenR : (d : ℝ)*(D*L-Q*A) = (content : ℝ)*den := by exact_mod_cast hDen
  have hid : splitCorrectionRatio D Q d ((A : ℝ)/L) ((B : ℝ)/L^2) 0 0 =
      ((Q : ℝ)*L)/((d : ℝ)*(D*L-Q*A)) := by
    calc
      _ = ((Q : ℝ)*(d : ℝ)⁻¹)/((D : ℝ)-Q*((A : ℝ)/L)) := by
        unfold splitCorrectionRatio
        simp only [sub_zero, mul_zero, add_zero]
        rw [← mul_assoc, mul_div_mul_right _ _ hK.ne']
      _ = _ := by field_simp
  apply cancelled_fraction_bound n den content hc
    (by rw [← hdenR]; exact mul_pos hdR hJL) hH hx0 hx1
  rw [hid, hnR, hdenR]

end
end SPLP.RatioCertificate
