/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarUniformMargin

/-! Kernel-checked counterexamples to monotone convergence in the printed
star-margin remark. Uniform bounds cover all later states, so no exponential
state enumeration is used in these proofs. -/
namespace SPLP.Star
noncomputable section
open Counter

theorem margin_8_1 : margin 3 8 1 = 54489617 / 18162796 := by
  have hq : prefixLength 8 1 = 8 := by decide
  have hB : bitSet 8 1 = {9} := by decide
  have ho : Counter.ones 8 1 = {8} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem margin_8_2 : (54489617 / 18162796 : ℝ) ≤ margin 3 8 2 := by
  have hq : prefixLength 8 2 = 7 := by decide
  have hB : bitSet 8 2 = {8} := by decide
  have ho : Counter.ones 8 2 = {7} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem margin_8_3 : (54489617 / 18162796 : ℝ) ≤ margin 3 8 3 := by
  have hq : prefixLength 8 3 = 7 := by decide
  have hB : bitSet 8 3 = {8, 9} := by decide
  have ho : Counter.ones 8 3 = {7, 8} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem positive_margin_minimum_8 :
    (∀ m, 0 < m → m ≤ 2 ^ 8 → (54489617 / 18162796 : ℝ) ≤ margin 3 8 m) ∧
      margin 3 8 1 = 54489617 / 18162796 := by
  refine ⟨?_, margin_8_1⟩
  intro m hm0 hm
  by_cases ht : m = 2 ^ 8
  · subst m
    rw [margin_terminal (by norm_num : (3 : ℝ) ≤ 3)]
    norm_num
  by_cases hsmall : m ≤ 3
  · interval_cases m
    · exact (margin_8_1).ge
    · exact margin_8_2
    · exact margin_8_3
  · have h := margin_late_strong (by norm_num : (3 : ℝ) ≤ 3)
      (b := 8) (by norm_num) (by omega : 4 ≤ m) (by omega : m < 2 ^ 8)
    linarith

theorem margin_9_1 : margin 3 9 1 = 840614709 / 280200686 := by
  have hq : prefixLength 9 1 = 9 := by decide
  have hB : bitSet 9 1 = {10} := by decide
  have ho : Counter.ones 9 1 = {9} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem margin_9_2 : (840614709 / 280200686 : ℝ) ≤ margin 3 9 2 := by
  have hq : prefixLength 9 2 = 8 := by decide
  have hB : bitSet 9 2 = {9} := by decide
  have ho : Counter.ones 9 2 = {8} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem margin_9_3 : (840614709 / 280200686 : ℝ) ≤ margin 3 9 3 := by
  have hq : prefixLength 9 3 = 8 := by decide
  have hB : bitSet 9 3 = {9, 10} := by decide
  have ho : Counter.ones 9 3 = {8, 9} := by decide
  rw [margin, coefficient_nonterminal 3 (by norm_num),
    ← closedPoint_total (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)]
  norm_num [total, closedPoint, hq, hB, ho, totalWeight, kappa,
    reciprocalSum, reciprocalSqSum, prefixWidth, prefixWidthSq, widths, width,
    Finset.sum_range_succ, Fin.sum_univ_succ, Fin.ext_iff]

theorem positive_margin_minimum_9 :
    (∀ m, 0 < m → m ≤ 2 ^ 9 → (840614709 / 280200686 : ℝ) ≤ margin 3 9 m) ∧
      margin 3 9 1 = 840614709 / 280200686 := by
  refine ⟨?_, margin_9_1⟩
  intro m hm0 hm
  by_cases ht : m = 2 ^ 9
  · subst m
    rw [margin_terminal (by norm_num : (3 : ℝ) ≤ 3)]
    norm_num
  by_cases hsmall : m ≤ 3
  · interval_cases m
    · exact (margin_9_1).ge
    · exact margin_9_2
    · exact margin_9_3
  · have h := margin_late_strong (by norm_num : (3 : ℝ) ≤ 3)
      (b := 9) (by norm_num) (by omega : 4 ≤ m) (by omega : m < 2 ^ 9)
    linarith

/-- Both complete positive-state minima exceed 3, and the minimum drops
when the dimension rises from nine to ten. -/
theorem positive_margin_minima_not_monotone :
    (3 : ℝ) < 54489617 / 18162796 ∧
    (3 : ℝ) < 840614709 / 280200686 ∧
    (840614709 / 280200686 : ℝ) < 54489617 / 18162796 ∧
    (∀ m, 0 < m → m ≤ 2 ^ 8 → (54489617 / 18162796 : ℝ) ≤ margin 3 8 m) ∧
    margin 3 8 1 = 54489617 / 18162796 ∧
    (∀ m, 0 < m → m ≤ 2 ^ 9 → (840614709 / 280200686 : ℝ) ≤ margin 3 9 m) ∧
    margin 3 9 1 = 840614709 / 280200686 := by
  exact ⟨by norm_num, by norm_num, by norm_num,
    positive_margin_minimum_8.1, positive_margin_minimum_8.2,
    positive_margin_minimum_9.1, positive_margin_minimum_9.2⟩

end
end SPLP.Star
