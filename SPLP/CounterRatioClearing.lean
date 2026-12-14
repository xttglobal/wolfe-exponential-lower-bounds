/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioSplit

namespace SPLP.Counter
noncomputable section

/-- Integral polynomial numerator after separate prefix/tail denominator clearing. -/
def clearedRatioNumerator (D Q d L M A B C E : ℝ) : ℝ :=
  Q*L*((M-d*C)*(L^2+Q*B)*M + E*((Q-d*D)*L+d*Q*A)*L)

def clearedRatioDenominator (D Q d L M A B C : ℝ) : ℝ :=
  d*M*(D*L*M-Q*(A*M+C*L))*(L^2+Q*B)

/-- Exact denominator-clearing identity. No coprimality assumption is needed:
L and M may be convenient common denominators, later reduced by certificates. -/
theorem splitCorrectionRatio_clear (D Q d L M A B C E : ℝ)
    (hd : d ≠ 0) (hL : L ≠ 0) (hM : M ≠ 0)
    (hJ : D*L*M-Q*(A*M+C*L) ≠ 0) (hK : L^2+Q*B ≠ 0) :
    splitCorrectionRatio D Q d (A/L) (B/L^2) (C/M) (E/M^2) =
      clearedRatioNumerator D Q d L M A B C E /
        clearedRatioDenominator D Q d L M A B C := by
  have hJF : D-Q*(A/L+C/M) = (D*L*M-Q*(A*M+C*L))/(L*M) := by
    field_simp
  have hKF : 1+Q*(B/L^2) = (L^2+Q*B)/L^2 := by field_simp
  have hJN : D-Q*(A/L+C/M) ≠ 0 := by
    rw [hJF]
    exact div_ne_zero hJ (mul_ne_zero hL hM)
  have hKN : 1+Q*(B/L^2) ≠ 0 := by
    rw [hKF]
    exact div_ne_zero hK (pow_ne_zero 2 hL)
  unfold splitCorrectionRatio clearedRatioNumerator clearedRatioDenominator
  field_simp

/-- The cleared denominator differs from the analytic denominator factor
by the fixed positive scaling d * L^3 * M^2. -/
theorem clearedRatioDenominator_factor (D Q d L M A B C : ℝ)
    (hL : L ≠ 0) (hM : M ≠ 0) :
    clearedRatioDenominator D Q d L M A B C =
      d*L^3*M^2*((D-Q*(A/L+C/M))*(1+Q*(B/L^2))) := by
  unfold clearedRatioDenominator
  field_simp

theorem clearedRatioDenominator_pos {D Q d L M A B C : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hM : 0 < M)
    (hJ : 0 < D-Q*(A/L+C/M)) (hK : 0 < 1+Q*(B/L^2)) :
    0 < clearedRatioDenominator D Q d L M A B C := by
  rw [clearedRatioDenominator_factor _ _ _ _ _ _ _ _ hL.ne' hM.ne']
  positivity

end
end SPLP.Counter
