/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingFreshTail

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

theorem cubic_binomial_lower {q : ℕ} (hq : 5 ≤ q) :
    ((q : ℝ) + 1) ^ 3 / 48 ≤ (q.choose 3 : ℝ) := by
  have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (((q : ℝ) + 1) / 2) * (((q : ℝ) + 1) / 2) * (((q : ℝ) + 1) / 2) ≤
      (q : ℝ) * (q - 1) * (q - 2) := by
    gcongr <;> nlinarith [sq_nonneg ((q : ℝ) - 1)]
  rw [Window.GraphComparison.choose_three_real (by omega : 3 ≤ q)]
  nlinarith only [hp]

theorem quadratic_pairs_lower {q : ℕ} (hq : 5 ≤ q) :
    ((q : ℝ) + 1) ^ 2 / 4 ≤ (q : ℝ) * (q - 1) := by
  have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (((q : ℝ) + 1) / 2) * (((q : ℝ) + 1) / 2) ≤ (q : ℝ) * (q - 1) := by
    gcongr <;> nlinarith [sq_nonneg ((q : ℝ) - 1)]
  nlinarith only [hp]

/-- Explicit cubic cost and quadratic-exponential failure, before
absorbing the harmless factor two. Formal q denotes k-1. -/
theorem fresh_cubic_quantitative {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {q : ℕ} (hq : 5 ≤ q) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < (b ^ 3 / 192) * ((q : ℝ) + 1) ^ 3) ≤
      2 * Real.exp (-(b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2)) := by
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
  have hb3b : b ^ 3 ≤ b := by
    have hs : b ^ 2 ≤ 1 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hs hb]
  have hQ := cubic_binomial_lower hq
  have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hcost : (b ^ 3 / 192) * ((q : ℝ) + 1) ^ 3 ≤
      (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4 := by
    have hh := mul_le_mul_of_nonneg_left hQ hb3
    push_cast
    nlinarith only [hh, hqr]
  have hfirst : b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2 ≤ b * q * (q - 1) / 48 := by
    have hh := mul_le_mul_of_nonneg_left (quadratic_pairs_lower hq) hb
    have hsmall := mul_le_mul_of_nonneg_right hb3b (sq_nonneg ((q : ℝ) + 1))
    have hpos := mul_nonneg hb (sq_nonneg ((q : ℝ) + 1))
    nlinarith only [hh, hsmall, hpos]
  have hsecond : b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2 ≤ b ^ 3 * (q.choose 3 : ℝ) / 16 := by
    have hp : ((q : ℝ) + 1) ^ 2 ≤ ((q : ℝ) + 1) ^ 3 := by
      have hh := mul_nonneg (sq_nonneg ((q : ℝ) + 1)) (show 0 ≤ (q : ℝ) by positivity)
      nlinarith only [hh]
    have hQ2 : ((q : ℝ) + 1) ^ 2 / 48 ≤ (q.choose 3 : ℝ) := by nlinarith only [hp, hQ]
    have hh := mul_le_mul_of_nonneg_left hQ2 hb3
    nlinarith only [hh]
  calc
    _ ≤ FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
        (freshDuration q w : ℝ) < (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4) :=
      FiniteCoins.mass_mono hb hb1 (fun _ hw => lt_of_lt_of_le hw hcost)
    _ ≤ Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16) :=
      fresh_cubic_lower_tail hb hb1 (by omega)
    _ ≤ Real.exp (-(b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2)) +
        Real.exp (-(b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2)) :=
      add_le_add (Real.exp_le_exp.mpr (by linarith only [hfirst]))
        (Real.exp_le_exp.mpr (by linarith only [hsecond]))
    _ = _ := by ring

theorem two_exp_neg_double_le_exp_neg {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.exp (-(2 * x)) ≤ Real.exp (-x) := by
  have he : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ Real.exp x * Real.exp (-(2 * x)) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Literal quantified meaning of the printed fixed-b asymptotic claim:
positive constants, one finite cutoff, all subsequent dimensions, with
no residual multiplicative factor in the failure probability. -/
theorem fresh_cubic_asymptotic {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
        (freshDuration q w : ℝ) < A * ((q : ℝ) + 1) ^ 3) ≤
        Real.exp (-(D * ((q : ℝ) + 1) ^ 2)) := by
  have hb3 : 0 < b ^ 3 := pow_pos hb 3
  obtain ⟨m, hm⟩ := exists_nat_gt (1536 / b ^ 3)
  refine ⟨b ^ 3 / 192, b ^ 3 / 1536, by positivity, by positivity, max 5 m, ?_⟩
  intro q hq
  have hq5 : 5 ≤ q := le_trans (le_max_left _ _) hq
  have hqm : m ≤ q := le_trans (le_max_right _ _) hq
  have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hmr : (m : ℝ) ≤ q := by exact_mod_cast hqm
  have hsq : (m : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hb3.le
  have hm' := (div_lt_iff₀ hb3).mp hm
  have hx : 1 ≤ b ^ 3 / 1536 * ((q : ℝ) + 1) ^ 2 := by nlinarith only [hm', hmul]
  have hh := fresh_cubic_quantitative hb.le hb1 hq5
  have he : b ^ 3 / 768 * ((q : ℝ) + 1) ^ 2 =
      2 * (b ^ 3 / 1536 * ((q : ℝ) + 1) ^ 2) := by ring
  rw [he] at hh
  exact hh.trans (two_exp_neg_double_le_exp_neg hx)

end
end SPLP.MatchingWindow
