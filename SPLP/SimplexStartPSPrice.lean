/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSGram

namespace SPLP.Simplex
noncomputable section

/-- The exact denominator D in the printed arbitrary-start calculation. -/
def startPSDenominator (j : ℕ) : ℝ :=
  136*(height (j+1))^2+676*(oscillation (j+1))^2+25*a j+36

/-- The printed numerator N, with K equal to the literal anchored scale. -/
def startPSNumerator (k : ℕ) (j : Fin k) : ℝ :=
  (oscillation (j.val+1))^2*(startScale k j*(100-400*a j.val-1500*(height (j.val+1))^2)-52)+
  (25*a j.val+100*(height (j.val+1))^2)*(startScale k j*(1+(height (j.val+1))^2)-1)

theorem startPSDenominator_pos (j : ℕ) : 0<startPSDenominator j := by
  unfold startPSDenominator
  have h := a_pos j
  positivity

theorem start_ps_distance_sq (k : ℕ) (j : Fin k) :
    ‖startVertex k j 0-startVertex k j 2‖^2=(startScale k j)^2*startPSDenominator j.val/16 := by
  rw [norm_sub_sq_real,start_p_norm_sq,start_s_norm_sq,start_p_s_inner]
  unfold startPSDenominator
  ring

/-- Direct verification of the paper's equation (start-price), at the
actual completed first point and with no free Gram-data assumptions. -/
theorem start_ps_r_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1-wolfeVertices k none) (firstPairPoint k j 0)=
      startScale k j*startPSNumerator k j/startPSDenominator j.val := by
  change inner ℝ (startVertex k j 1-wolfeVertices k none)
    (NegativePair.point (startVertex k j 0) (startVertex k j 2))=_
  simp only [NegativePair.point,inner_add_right,inner_smul_right,start_r_p_price,start_r_s_price]
  rw [NegativePair.theta,start_ps_distance_sq,start_s_norm_sq,start_p_s_inner]
  have hK : startScale k j≠0 := ne_of_gt (lt_trans (by norm_num) (startScale_gt_two k j))
  have hD := (startPSDenominator_pos j.val).ne'
  field_simp
  unfold startPSNumerator startPSDenominator
  ring

end
end SPLP.Simplex
