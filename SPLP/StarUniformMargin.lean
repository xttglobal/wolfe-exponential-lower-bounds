/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMargin

/-! Uniform bounds on the actual corral margin, including the terminal
coefficient. Later states can be bounded without enumerating binary words. -/
namespace SPLP.Star
noncomputable section
open Counter

def startCoefficient (c : ℝ) (b m : ℕ) : ℝ :=
  if m = 2 ^ b then terminalWeights c b none else activeWeights c b m none

def margin (c : ℝ) (b m : ℕ) : ℝ :=
  (b + 2 : ℝ) * startCoefficient c b m - ‖closedPoint c b m‖ ^ 2

theorem coefficient_nonterminal (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    startCoefficient c b m = 1 - totalWeight c (prefixLength b m) (bitSet b m) := by
  simp only [startCoefficient, if_neg hm.ne, activeWeights]

theorem coefficient_gt {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    3 / 4 < startCoefficient c b m := by
  rw [coefficient_nonterminal c hm]
  exact start_weight_pos hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)

theorem coefficient_gt_of_prefix {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (hq : 2 ≤ prefixLength b m) : 9 / 10 < startCoefficient c b m := by
  have hd : 10 ≤ width c (prefixLength b m) := by
    have hp := pow_le_pow_right₀ (show 1 ≤ c by linarith) hq
    change c ^ 2 ≤ c ^ (prefixLength b m) at hp
    unfold width
    nlinarith
  have hd0 : 0 < width c (prefixLength b m) := by linarith
  have hi : (width c (prefixLength b m))⁻¹ ≤ 1 / 10 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hd0 (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hL := (totalWeight_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)).2
  rw [coefficient_nonterminal c hm]
  linarith

theorem norm_sq_le_prefix {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ‖closedPoint c b m‖ ^ 2 ≤ (prefixLength b m : ℝ) * startCoefficient c b m := by
  rw [← closedPoint_total hc hm]
  calc
    total (closedPoint c b m) ≤ ∑ i : Fin (b + 1),
        if i.val < prefixLength b m then startCoefficient c b m else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < prefixLength b m
      · rw [if_pos hi]
        simpa only [startCoefficient, if_neg hm.ne] using closedPoint_le_start_weight hc hm i
      · rw [if_neg hi]
        by_cases hB : i ∈ Counter.ones b m
        · exact ((closedPoint_signs hc hm).2.1 i hB).le
        · rw [(closedPoint_signs hc hm).2.2 i (by omega) hB]
    _ = _ := by
      rw [← Finset.sum_filter, sum_fin_prefix (prefixLength_bounds hm).2
        (fun _ => startCoefficient c b m)]
      simp

theorem prefix_le_of_positive {b m : ℕ} (hm : 0 < m) : prefixLength b m ≤ b := by
  simp only [prefixLength, if_neg (by omega : m ≠ 0)]
  omega

theorem prefix_le_of_four {b m : ℕ} (hm : 4 ≤ m) (hbound : m < 2 ^ b) :
    prefixLength b m + 2 ≤ b := by
  have hlog : 2 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hm)
  have hloglt := (Nat.log2_lt (by omega : m ≠ 0)).mpr hbound
  simp only [prefixLength, if_neg (by omega : m ≠ 0)]
  omega

theorem margin_positive_state {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm0 : 0 < m) (hm : m < 2 ^ b) : 3 / 2 < margin c b m := by
  have ha := coefficient_gt hc hm
  have hn := norm_sq_le_prefix hc hm
  have hq : (prefixLength b m : ℝ) ≤ b := by exact_mod_cast prefix_le_of_positive hm0
  have hprod := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ startCoefficient c b m by linarith)
  unfold margin
  nlinarith

/-- All states from the fourth insertion onward have margin strictly above
3, until the terminal state. This is independent of the number of states. -/
theorem margin_late {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm4 : 4 ≤ m) (hm : m < 2 ^ b) : 3 < margin c b m := by
  have ha := coefficient_gt hc hm
  have hn := norm_sq_le_prefix hc hm
  have hq : (prefixLength b m : ℝ) + 2 ≤ b := by exact_mod_cast prefix_le_of_four hm4 hm
  have hprod := mul_nonneg (show 0 ≤ (b : ℝ) - prefixLength b m - 2 by linarith)
    (show 0 ≤ startCoefficient c b m by linarith)
  unfold margin
  nlinarith

/-- In dimension at least five, the same reduction gives the stronger
18/5 bound. Only the first three states can approach the limiting margin. -/
theorem margin_late_strong {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hb : 4 ≤ b)
    (hm4 : 4 ≤ m) (hm : m < 2 ^ b) : 18 / 5 < margin c b m := by
  have hn := norm_sq_le_prefix hc hm
  by_cases hq : 2 ≤ prefixLength b m
  · have ha := coefficient_gt_of_prefix hc hm hq
    have hqR : (prefixLength b m : ℝ) + 2 ≤ b := by exact_mod_cast prefix_le_of_four hm4 hm
    have hprod := mul_nonneg (show 0 ≤ (b : ℝ) - prefixLength b m - 2 by linarith)
      (show 0 ≤ startCoefficient c b m by linarith)
    unfold margin
    nlinarith
  · have hq1 : prefixLength b m = 1 := by have := (prefixLength_bounds hm).1; omega
    rw [hq1] at hn
    norm_num at hn
    have ha := coefficient_gt hc hm
    have hbR : (4 : ℝ) ≤ b := by exact_mod_cast hb
    have hprod := mul_nonneg (sub_nonneg.mpr hbR)
      (show 0 ≤ startCoefficient c b m by linarith)
    unfold margin
    nlinarith

theorem margin_initial (c : ℝ) (b : ℕ) : margin c b 0 = 1 := by
  have hp : (0 : ℕ) ≠ 2 ^ b := (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)).symm
  have ha : startCoefficient c b 0 = 1 := by
    simp [startCoefficient, hp, activeWeights, totalWeight, bitSet, Counter.ones,
      reciprocalSum, reciprocalSqSum]
  rw [margin, ha, closedPoint_initial, start_eq_ones]
  simp [norm_ones_sq]
  ring

theorem margin_terminal {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    margin c b (2 ^ b) = (b + 2 : ℝ) * (c / (1 + c)) := by
  have hd : (1 + c) ≠ 0 := by linarith
  rw [margin, startCoefficient, if_pos rfl, closedPoint_terminal]
  simp only [norm_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero, terminalWeights, widths, width,
    Fin.val_zero, zero_add, pow_one]
  field_simp
  ring

/-- The true global minimum, including the initial state, is exactly one. -/
theorem margin_global_minimum {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    margin c b 0 = 1 ∧ ∀ m ≤ 2 ^ b, 1 ≤ margin c b m := by
  refine ⟨margin_initial c b, ?_⟩
  intro m hm
  by_cases hzero : m = 0
  · subst m; rw [margin_initial]
  by_cases hterm : m = 2 ^ b
  · subst m
    rw [margin_terminal hc]
    have hratio : 3 / 4 ≤ c / (1 + c) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + c)]
      linarith
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hp := mul_nonneg hb (show 0 ≤ c / (1 + c) by linarith)
    nlinarith
  · exact (by norm_num : (1 : ℝ) ≤ 3 / 2).trans (margin_positive_state hc (by omega) (by omega)).le

end
end SPLP.Star
