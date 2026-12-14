/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinLinear
import SPLP.FiniteCoinMonotone
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

theorem exp_neg_half_le_five_eighths : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
  have hp : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hm : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-(1 / 2 : ℝ))).le
  rw [hm] at h
  linarith

/-- A fixed exponential tilt and a rational chord give the printed
Chernoff constant without optimizing logarithms. -/
theorem exp_neg_half_chord {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x / 2) ≤ 1 - 3 * x / 8 := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (-(1 / 2 : ℝ))) (show 0 ≤ 1 - x by linarith) hx (by ring)
  have he : (1 - x) • (0 : ℝ) + x • (-(1 / 2 : ℝ)) = -x / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [he] at hc
  have hc' : Real.exp (-x / 2) ≤ (1 - x) + x * Real.exp (-(1 / 2 : ℝ)) := by
    simpa only [smul_eq_mul, Real.exp_zero, mul_one] using hc
  have hh := mul_le_mul_of_nonneg_left exp_neg_half_le_five_eighths hx
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weightedCoinSum (a : ι → ℝ) (w : ι → Bool) : ℝ :=
  ∑ i, a i * ((w i).toNat : ℝ)

theorem weightedCoinSum_exp_product (b : ℝ) (a : ι → ℝ) :
    expectation b (fun w => Real.exp (-weightedCoinSum a w / 2)) =
      ∏ i, ((1 - b) + b * Real.exp (-a i / 2)) := by
  have h (w : ι → Bool) : Real.exp (-weightedCoinSum a w / 2) =
      ∏ i, Real.exp (-a i * ((w i).toNat : ℝ) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [weightedCoinSum, neg_mul, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  simp_rw [h]
  rw [expectation_product b (fun i (v : Bool) => Real.exp (-a i * (v.toNat : ℝ) / 2))]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_div, Real.exp_zero, mul_one]

theorem weightedCoinSum_exp_le {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    expectation b (fun w => Real.exp (-weightedCoinSum a w / 2)) ≤
      Real.exp (-(3 * b * ∑ i, a i) / 8) := by
  rw [weightedCoinSum_exp_product]
  calc
    _ ≤ ∏ i, Real.exp (-(3 * b * a i) / 8) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg (sub_nonneg.mpr hb1) (mul_nonneg hb (Real.exp_pos _).le)
      · intro i _
        have hh := mul_le_mul_of_nonneg_left (exp_neg_half_chord (ha i) (ha1 i)) hb
        have hlinear : (1 - b) + b * Real.exp (-a i / 2) ≤ 1 - 3 * b * a i / 8 := by
          nlinarith only [hh]
        apply hlinear.trans
        have he := Real.add_one_le_exp (-(3 * b * a i) / 8)
        linarith only [he]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.mul_sum, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-- Finite weighted Bernoulli lower tail with the exact constant 1/8.
Weights lie in [0,1]; scaling supplies the manuscript's bounded-weight
version. This is proved directly on the original product coin law. -/
theorem weightedCoinSum_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    mass b (fun w => weightedCoinSum a w < (b * ∑ i, a i) / 2) ≤
      Real.exp (-(b * ∑ i, a i) / 8) := by
  let μ : ℝ := b * ∑ i, a i
  have hm : expectation b (fun w => Real.exp (-weightedCoinSum a w / 2)) ≤ Real.exp (-3 * μ / 8) := by
    simpa only [μ, neg_mul, mul_assoc] using weightedCoinSum_exp_le hb hb1 a ha ha1
  rw [mass_eq_expectation_indicator]
  calc
    _ ≤ expectation b (fun w => Real.exp (μ / 4) * Real.exp (-weightedCoinSum a w / 2)) := by
      apply expectation_mono hb hb1
      intro w
      by_cases he : weightedCoinSum a w < μ / 2
      · rw [if_pos he, ← Real.exp_add]
        calc
          (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      · rw [if_neg he]
        positivity
    _ = Real.exp (μ / 4) * expectation b (fun w => Real.exp (-weightedCoinSum a w / 2)) := by
      simpa using expectation_affine b (Real.exp (μ / 4)) 0
        (fun w : ι → Bool => Real.exp (-weightedCoinSum a w / 2)) (fun _ => 0)
    _ ≤ Real.exp (μ / 4) * Real.exp (-3 * μ / 8) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [μ]
      ring

end
end SPLP.FiniteCoins
