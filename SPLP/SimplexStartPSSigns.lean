/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSPrice

namespace SPLP.Simplex
noncomputable section

theorem a_le_one_div_65 {j : ℕ} (hj : 1 ≤ j) : a j ≤ 1/65 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hp : (64:ℝ) ≤ 64^(i+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) (show 1 ≤ i+1 by omega)
  have hm : (65:ℝ) ≤ mass (i+1) := by rw [mass_succ]; linarith [mass_ge_one i]
  simpa only [a,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<65) hm

theorem start_height_sq_le_one_div_4096 {j : ℕ} (hj : 1 ≤ j) : (height (j+1))^2 ≤ 1/4096 := by
  have hp : (4096:ℝ) ≤ 64^(j+1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) (show 2 ≤ j+1 by omega)
    norm_num at h
    exact h
  rw [height_sq]
  simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4096) hp

theorem startPSNumerator_first_negative (k : ℕ) (j : Fin k) (hj : j.val=0) :
    startPSNumerator k j<0 := by
  have hK := startScale_gt_two k j
  unfold startPSNumerator
  rw [hj]
  norm_num [height,oscillation]
  linarith

theorem startPSNumerator_later_positive (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val) :
    0<startPSNumerator k j := by
  have hK := startScale_gt_two k j
  have ha := a_le_one_div_65 hj
  have hH := start_height_sq_le_one_div_4096 hj
  have ha0 := a_pos j.val
  have hH0 := sq_nonneg (height (j.val+1))
  have hB : 93<100-400*a j.val-1500*(height (j.val+1))^2 := by linarith
  have hKB : 0<startScale k j*(100-400*a j.val-1500*(height (j.val+1))^2)-52 := by
    have hprod := mul_lt_mul hK hB.le (by norm_num : (0:ℝ)<93) (by linarith : 0 ≤ startScale k j)
    linarith
  have hZ : 0<25*a j.val+100*(height (j.val+1))^2 := by positivity
  have htail : 0<startScale k j*(1+(height (j.val+1))^2)-1 := by
    have h := mul_nonneg (by linarith : 0 ≤ startScale k j) hH0
    nlinarith
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hKB.le) (mul_pos hZ htail)

theorem start_ps_r_price_negative (k : ℕ) (j : Fin k) (hj : j.val=0) :
    inner ℝ (startVertex k j 1-wolfeVertices k none) (firstPairPoint k j 0)<0 := by
  rw [start_ps_r_price]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [startScale_gt_two k j])
    (startPSNumerator_first_negative k j hj)) (startPSDenominator_pos j.val)

theorem start_ps_r_price_positive (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val) :
    0 < inner ℝ (startVertex k j 1-wolfeVertices k none) (firstPairPoint k j 0) := by
  rw [start_ps_r_price]
  exact div_pos (mul_pos (by linarith [startScale_gt_two k j])
    (startPSNumerator_later_positive k j hj)) (startPSDenominator_pos j.val)

end
end SPLP.Simplex
