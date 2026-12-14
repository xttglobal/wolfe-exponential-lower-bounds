/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPositiveCorrals

namespace SPLP.Window.SeparatedWidths
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ} {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ}
variable (h : SeparatedWidths d e a ρ)
include h

/-- Retaining the factor 5/4 removes the later need for a separate U' bound. -/
theorem scale_sharp (F : Rows (Fin n)) : scale d e F ≤ (5 / 4 : ℝ) * prefixSum d := by
  have hm : |prefixSq d * momentOne e F| ≤ prefixSum d / 4 := by
    rw [abs_mul, abs_of_nonneg h.square_nonneg]
    exact h.scaled_moment_one F
  have hml := (abs_le.mp hm).1
  have hE : 0 ≤ momentTwo e F := Finset.sum_nonneg (fun i _ => sq_nonneg (F.gamma i / e i))
  have hden : 1 ≤ 1 + prefixSq d * momentTwo e F := by
    have := mul_nonneg h.square_nonneg hE
    linarith
  apply (div_le_iff₀ (denominator_pos d e F)).mpr
  have ht := mul_le_mul_of_nonneg_left hden
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) h.sum_nonneg)
  nlinarith only [ht, hml]

theorem perturbation_third_decay (F : Rows (Fin n)) (i : Fin n) :
    |scale d e F * F.gamma i / e i| ≤ (1 / 3 : ℝ) * (2 * ρ) ^ i.val := by
  have hs := (h.scale_bounds F).1
  have hp : 0 ≤ (2 * ρ) ^ i.val := pow_nonneg (by linarith [h.rho_pos]) _
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hs]
  calc
    _ ≤ ((5 / 4 : ℝ) * prefixSum d) * (a * (2 * ρ) ^ i.val) :=
      mul_le_mul (h.scale_sharp F) (h.gamma_div_bound F i) (abs_nonneg _)
        (mul_nonneg (by norm_num) h.sum_nonneg)
    _ = ((5 / 4 : ℝ) * (prefixSum d * a)) * (2 * ρ) ^ i.val := by ring
    _ ≤ (1 / 3 : ℝ) * (2 * ρ) ^ i.val := by
      apply mul_le_mul_of_nonneg_right _ hp
      nlinarith only [h.prefix_sum, h.rho_le]

theorem perturbation_third (F : Rows (Fin n)) (i : Fin n) :
    |scale d e F * F.gamma i / e i| ≤ (1 / 3 : ℝ) := by
  have hp : (2 * ρ) ^ i.val ≤ 1 := pow_le_one₀ (by linarith [h.rho_pos]) (by linarith [h.rho_le])
  exact (h.perturbation_third_decay F i).trans (by linarith)

theorem target_fixed_bounds (F : Rows (Fin n)) (i : Fin n) :
    ((3 / 5 : ℝ) * a) * ρ ^ i.val ≤ target d e F i ∧
    |target d e F i| ≤ ((4 / 3 : ℝ) * a) * ρ ^ i.val := by
  have hp := abs_le.mp (h.perturbation_third F i)
  have hn : 0 ≤ 1 + scale d e F * F.gamma i / e i := by linarith only [hp.1]
  have hx : 0 ≤ a * ρ ^ i.val := mul_nonneg h.a_pos.le (pow_nonneg h.rho_pos.le _)
  have hlo : (9 / 10 : ℝ) * (a * ρ ^ i.val) ≤ (e i)⁻¹ :=
    (mul_le_mul_of_nonneg_right (by linarith [h.rho_le]) hx).trans (h.reciprocal_lower i)
  have hid : target d e F i = (1 + scale d e F * F.gamma i / e i) * (e i)⁻¹ := by
    rw [target, div_eq_mul_inv]
  constructor
  · have ht := mul_le_mul (show (2 / 3 : ℝ) ≤ 1 + scale d e F * F.gamma i / e i by linarith only [hp.1])
      hlo (by positivity) hn
    rw [hid]
    nlinarith only [ht]
  · rw [abs_of_pos (h.target_bounds F i).1, hid]
    have ht := mul_le_mul (show 1 + scale d e F * F.gamma i / e i ≤ (4 / 3 : ℝ) by linarith only [hp.2])
      (h.reciprocal_upper i) (inv_nonneg.mpr (h.window_pos i).le) (by norm_num)
    nlinarith only [ht]

theorem tail_factor_eighth : ρ / (1 - 2 * ρ) ≤ (1 / 8 : ℝ) := by
  apply (div_le_iff₀ h.denominator).mpr
  linarith [h.rho_le]

theorem coefficient_fixed_bounds (F : Rows (Fin n)) (i : Fin n) :
    (13 / 30 : ℝ) * a * ρ ^ i.val ≤ coefficients d e F i ∧
    |coefficients d e F i| ≤ (3 / 2 : ℝ) * a * ρ ^ i.val := by
  have hA : 0 ≤ (4 / 3 : ℝ) * a := mul_nonneg (by norm_num) h.a_pos.le
  have hlo := solve_geometric_lower F (target d e F) hA h.rho_pos.le h.rho_half
    (fun j => (h.target_fixed_bounds F j).2) (fun j => (h.target_fixed_bounds F j).1) i
  have hup := solve_geometric F (target d e F) hA h.rho_pos.le h.rho_half
    (fun j => (h.target_fixed_bounds F j).2) i
  have htail := mul_le_mul_of_nonneg_left h.tail_factor_eighth hA
  have hp : 0 ≤ ρ ^ i.val := pow_nonneg h.rho_pos.le _
  constructor
  · have hb : (13 / 30 : ℝ) * a ≤ (3 / 5 : ℝ) * a - ((4 / 3 : ℝ) * a) * ρ / (1 - 2 * ρ) := by
      simp only [div_eq_mul_inv] at htail ⊢
      nlinarith only [htail]
    exact (mul_le_mul_of_nonneg_right hb hp).trans hlo
  · have hf : (1 - ρ) / (1 - 2 * ρ) ≤ (9 / 8 : ℝ) := by
      apply (div_le_iff₀ h.denominator).mpr
      linarith [h.rho_le]
    have hb := mul_le_mul_of_nonneg_left hf hA
    have hb' : ((4 / 3 : ℝ) * a) * (1 - ρ) / (1 - 2 * ρ) ≤ (3 / 2 : ℝ) * a := by
      simp only [div_eq_mul_inv] at hb ⊢
      nlinarith only [hb]
    exact hup.trans (mul_le_mul_of_nonneg_right hb' hp)

theorem reciprocal_solve_lower (F : Rows (Fin n)) (i : Fin n) :
    (31 / 40 : ℝ) * a * ρ ^ i.val ≤ F.solve (fun r => (e r)⁻¹) i := by
  have hlo (j : Fin n) : ((9 / 10 : ℝ) * a) * ρ ^ j.val ≤ (e j)⁻¹ := by
    have hx := mul_le_mul_of_nonneg_right (show (9 / 10 : ℝ) ≤ 1 - ρ by linarith [h.rho_le])
      (mul_nonneg h.a_pos.le (pow_nonneg h.rho_pos.le j.val))
    have hx' : ((9 / 10 : ℝ) * a) * ρ ^ j.val ≤ (1 - ρ) * (a * ρ ^ j.val) := by
      simpa only [mul_assoc] using hx
    exact hx'.trans (h.reciprocal_lower j)
  have hup (j : Fin n) : |(e j)⁻¹| ≤ a * ρ ^ j.val := by
    rw [abs_of_pos (inv_pos.mpr (h.window_pos j))]
    exact h.reciprocal_upper j
  have hb := solve_geometric_lower F _ h.a_pos.le h.rho_pos.le h.rho_half hup hlo i
  have ht := mul_le_mul_of_nonneg_left h.tail_factor_eighth h.a_pos.le
  have hl : (31 / 40 : ℝ) * a ≤ (9 / 10 : ℝ) * a - a * ρ / (1 - 2 * ρ) := by
    simp only [div_eq_mul_inv] at ht ⊢
    nlinarith only [ht]
  exact (mul_le_mul_of_nonneg_right hl (pow_nonneg h.rho_pos.le _)).trans hb

theorem insertion_numerator_lower (F : Rows (Fin n)) (hQ : 0 < prefixSq d) :
    (3 / 8 : ℝ) * a / ρ ≤ prefixSum d / prefixSq d - momentOne e F := by
  have hratio : a / (2 * ρ) ≤ prefixSum d / prefixSq d := by
    apply (div_le_div_iff₀ (by linarith [h.rho_pos]) hQ).mpr
    nlinarith only [h.prefix_square]
  have hEr := mul_le_mul_of_nonneg_right
    ((le_abs_self (momentOne e F)).trans (h.moment_one_bound F)) h.rho_pos.le
  have htail := mul_le_mul_of_nonneg_left h.tail_factor_eighth h.a_pos.le
  have hE : momentOne e F * ρ ≤ a / 8 := by
    simp only [div_eq_mul_inv] at hEr htail ⊢
    nlinarith only [hEr, htail]
  have hD : a / 2 ≤ (prefixSum d / prefixSq d) * ρ := by
    have ht := mul_le_mul_of_nonneg_right hratio h.rho_pos.le
    have hid : a / (2 * ρ) * ρ = a / 2 := by field_simp [h.rho_pos.ne']
    rwa [hid] at ht
  apply (div_le_iff₀ h.rho_pos).mpr
  nlinarith only [hD, hE]

end
end SPLP.Window.SeparatedWidths
