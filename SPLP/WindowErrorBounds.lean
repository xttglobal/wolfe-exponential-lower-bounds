/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowSharpBounds

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

def errorTarget (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) (i : Fin n) : ℝ :=
  (scale d e F * F.gamma i / e i) * (e i)⁻¹
def errorWeights (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) : Fin n → ℝ :=
  F.solve (errorTarget d e F)

theorem coefficients_error_decomposition (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) :
    coefficients d e F = F.solve (fun i => (e i)⁻¹) + errorWeights d e F := by
  have ht : target d e F = (fun i => (e i)⁻¹) + errorTarget d e F := by
    funext i
    simp only [target, errorTarget, Pi.add_apply]
    ring
  rw [coefficients, ht, F.solve_add]
  rfl

namespace SeparatedWidths
variable {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ} (h : SeparatedWidths d e a ρ)
include h

theorem error_target_decay (F : Rows (Fin n)) (i : Fin n) :
    |errorTarget d e F i| ≤ (a / 3) * (2 * ρ ^ 2) ^ i.val := by
  rw [errorTarget, abs_mul, abs_of_pos (inv_pos.mpr (h.window_pos i))]
  calc
    _ ≤ ((1 / 3 : ℝ) * (2 * ρ) ^ i.val) * (a * ρ ^ i.val) :=
      mul_le_mul (h.perturbation_third_decay F i) (h.reciprocal_upper i)
        (inv_nonneg.mpr (h.window_pos i).le)
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith [h.rho_pos]) _))
    _ = (a / 3) * (2 * ρ ^ 2) ^ i.val := by
      calc
        _ = (a / 3) * ((2 * ρ) ^ i.val * ρ ^ i.val) := by ring
        _ = (a / 3) * ((2 * ρ) * ρ) ^ i.val := by rw [← mul_pow]
        _ = _ := by congr 2 <;> ring

theorem error_weights_decay (F : Rows (Fin n)) (i : Fin n) :
    |errorWeights d e F i| ≤ (25 / 72 : ℝ) * a * (2 * ρ ^ 2) ^ i.val := by
  have hr : 0 ≤ 2 * ρ ^ 2 := by positivity
  have hr' : 2 * ρ ^ 2 ≤ (1 / 50 : ℝ) := by nlinarith [h.rho_pos, h.rho_le]
  have hh : 2 * ρ ^ 2 < (1 / 2 : ℝ) := by linarith
  have hden : 0 < 1 - 2 * (2 * ρ ^ 2) := by linarith
  have hA : 0 ≤ a / 3 := div_nonneg h.a_pos.le (by norm_num)
  have hs := solve_geometric F (errorTarget d e F) hA hr hh (h.error_target_decay F) i
  have hf : (1 - 2 * ρ ^ 2) / (1 - 2 * (2 * ρ ^ 2)) ≤ (25 / 24 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hm := mul_le_mul_of_nonneg_left hf hA
  have hb : (a / 3) * (1 - 2 * ρ ^ 2) / (1 - 2 * (2 * ρ ^ 2)) ≤ (25 / 72 : ℝ) * a := by
    simp only [div_eq_mul_inv] at hm ⊢
    nlinarith only [hm]
  exact hs.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hr _))

end SeparatedWidths
end
end SPLP.Window
