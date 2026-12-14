/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteUniformTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace SPLP.FiniteUniform
noncomputable section
open scoped Classical

/-- A finite generating function determines the centered exponential moment. -/
theorem centered_binomial_moment {α : Type} [Fintype α] (B : α → ℕ) (m : ℕ)
    (hmoment : ∀ a : ℝ, mean (fun x => a ^ B x) = ((1 + a) / 2) ^ m) (t : ℝ) :
    mean (fun x => Real.exp (-t * ((B x : ℝ) - m / 2))) = Real.cosh (t / 2) ^ m := by
  have he (x : α) : Real.exp (-t * ((B x : ℝ) - m / 2)) =
      Real.exp (t * m / 2) * Real.exp (-t) ^ B x := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [mean_const_mul, hmoment]
  rw [show t * (m : ℝ) / 2 = (m : ℝ) * (t / 2) by ring, Real.exp_nat_mul, ← mul_pow]
  congr 1
  have hex : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_div_assoc, mul_add, mul_one, hex, Real.cosh_eq]

theorem centered_binomial_moment_le {α : Type} [Fintype α] (B : α → ℕ) (m : ℕ)
    (hmoment : ∀ a : ℝ, mean (fun x => a ^ B x) = ((1 + a) / 2) ^ m) (t : ℝ) :
    mean (fun x => Real.exp (-t * ((B x : ℝ) - m / 2))) ≤ Real.exp (m * t ^ 2 / 8) := by
  rw [centered_binomial_moment B m hmoment]
  have hh := pow_le_pow_left₀ (Real.cosh_pos (t / 2)).le (Real.cosh_le_exp_half_sq (t / 2)) m
  rw [← Real.exp_nat_mul] at hh
  convert hh using 1 <;> congr 1 <;> ring

/-- The lower-tail estimate used in the printed random-fixed theorem.
Only the exact finite generating function is required. -/
theorem binomial_lower_tail {α : Type} [Fintype α] (B : α → ℕ) (m : ℕ)
    (hmoment : ∀ a : ℝ, mean (fun x => a ^ B x) = ((1 + a) / 2) ^ m)
    {ε : ℝ} (hε : 0 < ε) :
    probability (fun x => (B x : ℝ) < (1 / 2 - ε) * m) ≤ Real.exp (-2 * ε ^ 2 * m) := by
  let t : ℝ := 4 * ε
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hh := markov_event (fun x => Real.exp (-t * ((B x : ℝ) - m / 2)))
    (fun x => (B x : ℝ) < (1 / 2 - ε) * m)
    (Real.exp_pos (t * ε * m)) (fun x => (Real.exp_pos _).le) (by
      intro x hx
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_left hx.le ht
      nlinarith)
  have hb := div_le_div_of_nonneg_right (centered_binomial_moment_le B m hmoment t)
    (Real.exp_pos (t * ε * m)).le
  apply (hh.trans hb).trans_eq
  rw [← Real.exp_sub]
  congr 1
  dsimp [t]
  ring

end
end SPLP.FiniteUniform
