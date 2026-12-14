/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCounterPoints
import SPLP.MatchingCounter

/-! A uniform gap at every completed nonterminal counter state. -/
namespace SPLP.Counter
noncomputable section

theorem first_width_tail_bounds {c : ℝ} (hc : 3 ≤ c) (B : Finset ℕ)
    (hB : ∀ j ∈ B, 1 < j) :
    width c 1 * reciprocalSum c B < 2 / 3 ∧
      (width c 1) ^ 2 * reciprocalSqSum c B < 1 / 2 := by
  have hc0 : 0 < c := by linarith
  have hd : 0 < c - 1 := by linarith
  have hd2 : 0 < c ^ 2 - 1 := by nlinarith
  have hw := width_pos hc0.le 1
  have h1 : reciprocalSum c B < 1 / (c * (c - 1)) := by
    simpa only [reciprocalSum, pow_one, inv_eq_one_div, div_div] using
      reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) 1
        (p := 1) (by decide) B hB
  have h2 : reciprocalSqSum c B < 1 / (c ^ 2 * (c ^ 2 - 1)) := by
    simpa only [reciprocalSqSum, pow_one, inv_eq_one_div, div_div] using
      reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) 1
        (p := 2) (by decide) B hB
  constructor
  · apply (mul_lt_mul_of_pos_left h1 hw).trans_le
    rw [mul_one_div, div_le_iff₀ (mul_pos hc0 hd)]
    simp only [width, pow_one]
    nlinarith [sq_nonneg (c - 3)]
  · apply (mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hw)).trans_le
    rw [mul_one_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hc0) hd2)]
    have hs : (1 + c) ^ 2 ≤ 2 * c ^ 2 := by nlinarith [sq_nonneg (c - 3)]
    have hm := mul_nonneg (sq_nonneg c) (show 0 ≤ c ^ 2 - 5 by nlinarith)
    simp only [width, pow_one]
    nlinarith

/-- Only the first prefix coordinate is needed. For longer prefixes the
existing separation estimate gives a stronger bound than the stated one. -/
theorem first_prefix_accuracy {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q)
    (B : Finset ℕ) (hB : ∀ j ∈ B, q < j) :
    2 / 9 < 1 - width c 1 * totalWeight c q B := by
  by_cases hq1 : q = 1
  · subst q
    obtain ⟨h1, h2⟩ := first_width_tail_bounds hc B hB
    have hden : 0 < 1 + (width c 1) ^ 2 * reciprocalSqSum c B := by
      have := reciprocalSqSum_nonneg c B
      positivity
    have heq : 1 - width c 1 * totalWeight c 1 B =
        (1 - width c 1 * reciprocalSum c B) /
          (1 + (width c 1) ^ 2 * reciprocalSqSum c B) := by
      rw [totalWeight_formula]
      simp only [prefixWidth, prefixWidthSq, Finset.sum_range_one, zero_add]
      field_simp
      ring
    rw [heq, lt_div_iff₀ hden]
    nlinarith
  · have hq2 : 2 ≤ q := by omega
    have hW := (totalWeight_bounds hc hq B hB).2
    have hd := width_pos (show 0 ≤ c by linarith) q
    have hsep := width_adjacent_separation hc (r := 1) (by decide)
    have hmono := width_mono (show 1 ≤ c by linarith) hq2
    have hd1 := width_pos (show 0 ≤ c by linarith) 1
    have hsmall : width c 1 * (width c q)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hd]
      norm_num at hsep
      linarith
    have hlt := mul_lt_mul_of_pos_left hW hd1
    linarith

theorem closedPoint_first_accuracy {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    2 / 9 < closedPoint c b m (0 : Fin (b + 1)) := by
  have hq := (prefixLength_bounds hm).1
  rw [closedPoint_apply hm, if_pos (show (0 : Fin (b + 1)).val < prefixLength b m by change 0 < prefixLength b m; omega)]
  exact first_prefix_accuracy hc hq (bitSet b m) (bitSet_after_prefix hm)

theorem closedPoint_norm_accuracy {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    2 / 9 < ‖closedPoint c b m‖ := by
  have h := closedPoint_first_accuracy hc hm
  have hn := PiLp.norm_apply_le (p := (2 : ENNReal)) (closedPoint c b m) (0 : Fin (b + 1))
  exact h.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hn))

end
end SPLP.Counter
