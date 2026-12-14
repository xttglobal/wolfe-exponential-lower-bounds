/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowExponentialWidths

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

/-- Scalar separation data, independent of support rows and of the
algorithm. The literal exponential widths satisfy it below. -/
structure SeparatedWidths (d : π → ℝ) (e : Fin n → ℝ) (a ρ : ℝ) : Prop where
  rho_pos : 0 < ρ
  rho_le : ρ ≤ 1 / 10
  a_pos : 0 < a
  a_le : a ≤ ρ
  prefix_pos : ∀ i, 0 < d i
  window_pos : ∀ i, 0 < e i
  reciprocal_lower : ∀ i, (1 - ρ) * (a * ρ ^ i.val) ≤ (e i)⁻¹
  reciprocal_upper : ∀ i, (e i)⁻¹ ≤ a * ρ ^ i.val
  prefix_sum : prefixSum d * a ≤ (7 / 3 : ℝ) * ρ
  prefix_square : prefixSq d * a ≤ 2 * ρ * prefixSum d
  prefix_coordinate : ∀ i, d i * a ≤ 2 * ρ

theorem exponential_separated {c : ℝ} (hc : 10 ≤ c) (q n : ℕ) :
    SeparatedWidths (prefixWidths c q) (windowWidths c q n) (widthScale c q) c⁻¹ where
  rho_pos := (Estimates.reciprocal_range hc).1
  rho_le := (Estimates.reciprocal_range hc).2
  a_pos := widthScale_pos (by linarith) q
  a_le := widthScale_le_inv (by linarith) q
  prefix_pos i := Counter.width_pos (by linarith) _
  window_pos i := Counter.width_pos (by linarith) _
  reciprocal_lower i := (window_reciprocal_bounds (by linarith) q n i).1
  reciprocal_upper i := (window_reciprocal_bounds (by linarith) q n i).2
  prefix_sum := prefix_sum_normalized (by linarith) q
  prefix_square := prefix_square_normalized (by linarith) q
  prefix_coordinate i := prefix_coordinate_normalized (by linarith) q i

namespace SeparatedWidths
variable {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ} (h : SeparatedWidths d e a ρ)
include h

theorem denominator : 0 < 1 - 2 * ρ := by linarith [h.rho_le]
theorem rho_half : ρ < 1 / 2 := by linarith [h.rho_le]
theorem t0_bounds : 0 ≤ Estimates.t0 ρ ∧ Estimates.t0 ρ ≤ 7 / 15 := by
  unfold Estimates.t0
  constructor <;> linarith [h.rho_pos, h.rho_le]
theorem sum_nonneg : 0 ≤ prefixSum d := Finset.sum_nonneg (fun i _ => (h.prefix_pos i).le)
theorem square_nonneg : 0 ≤ prefixSq d := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
theorem window_ne (i : Fin n) : e i ≠ 0 := (h.window_pos i).ne'

theorem gamma_div_bound (F : Rows (Fin n)) (i : Fin n) :
    |F.gamma i / e i| ≤ a * (2 * ρ) ^ i.val := by
  rw [abs_div, abs_of_pos (h.window_pos i), div_eq_mul_inv]
  have hb := mul_le_mul (gamma_pow_bound F i) (h.reciprocal_upper i)
    (inv_nonneg.mpr (h.window_pos i).le) (by positivity : (0 : ℝ) ≤ 2 ^ i.val)
  apply hb.trans_eq
  rw [mul_pow]
  ring

theorem moment_one_bound (F : Rows (Fin n)) : |momentOne e F| ≤ a / (1 - 2 * ρ) := by
  calc
    _ ≤ ∑ i : Fin n, |F.gamma i / e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, a * (2 * ρ) ^ i.val := Finset.sum_le_sum (fun i _ => h.gamma_div_bound F i)
    _ = a * ∑ t ∈ Finset.Ico 0 n, (2 * ρ) ^ t := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      simp
    _ ≤ a * ((2 * ρ) ^ 0 / (1 - 2 * ρ)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by linarith [h.rho_pos])
        (by linarith [h.rho_le])) h.a_pos.le
    _ = _ := by simp [div_eq_mul_inv]

theorem scaled_moment_one (F : Rows (Fin n)) : prefixSq d * |momentOne e F| ≤ prefixSum d / 4 := by
  have hDρ := mul_le_mul_of_nonneg_right h.rho_le h.sum_nonneg
  calc
    _ ≤ prefixSq d * (a / (1 - 2 * ρ)) :=
      mul_le_mul_of_nonneg_left (h.moment_one_bound F) h.square_nonneg
    _ = (prefixSq d * a) / (1 - 2 * ρ) := by ring
    _ ≤ (2 * ρ * prefixSum d) / (1 - 2 * ρ) :=
      div_le_div_of_nonneg_right h.prefix_square h.denominator.le
    _ ≤ _ := by
      apply (div_le_iff₀ h.denominator).mpr
      nlinarith only [hDρ]

theorem scale_bounds (F : Rows (Fin n)) :
    0 ≤ scale d e F ∧ scale d e F ≤ 2 * prefixSum d ∧
      (0 < prefixSum d → 0 < scale d e F) := by
  have hm : |prefixSq d * momentOne e F| ≤ prefixSum d / 4 := by
    rw [abs_mul, abs_of_nonneg h.square_nonneg]
    exact h.scaled_moment_one F
  have hml := (abs_le.mp hm).1
  have hmu := (abs_le.mp hm).2
  have hnum : 0 ≤ prefixSum d - prefixSq d * momentOne e F := by linarith [h.sum_nonneg]
  have hE : 0 ≤ momentTwo e F := Finset.sum_nonneg (fun i _ => sq_nonneg (F.gamma i / e i))
  have hden : 1 ≤ 1 + prefixSq d * momentTwo e F := by
    have := mul_nonneg h.square_nonneg hE
    linarith
  refine ⟨div_nonneg hnum (denominator_pos d e F).le, ?_, ?_⟩
  · apply (div_le_iff₀ (denominator_pos d e F)).mpr
    have ht := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * prefixSum d by linarith [h.sum_nonneg])
    nlinarith only [ht, hml, h.sum_nonneg]
  · intro hD
    exact div_pos (by linarith only [hmu, hD]) (denominator_pos d e F)

theorem perturbation_decay (F : Rows (Fin n)) (i : Fin n) :
    |scale d e F * F.gamma i / e i| ≤ Estimates.t0 ρ * (2 * ρ) ^ i.val := by
  have hs := h.scale_bounds F
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hs.1]
  have hp : 0 ≤ (2 * ρ) ^ i.val := pow_nonneg (by linarith [h.rho_pos]) _
  calc
    _ ≤ (2 * prefixSum d) * (a * (2 * ρ) ^ i.val) :=
      mul_le_mul hs.2.1 (h.gamma_div_bound F i) (abs_nonneg _) (by linarith [h.sum_nonneg])
    _ = 2 * (prefixSum d * a) * (2 * ρ) ^ i.val := by ring
    _ ≤ 2 * ((7 / 3 : ℝ) * ρ) * (2 * ρ) ^ i.val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.prefix_sum (by norm_num)) hp
    _ = _ := by unfold Estimates.t0; ring

theorem perturbation_bound (F : Rows (Fin n)) (i : Fin n) :
    |scale d e F * F.gamma i / e i| ≤ Estimates.t0 ρ := by
  have hp : (2 * ρ) ^ i.val ≤ 1 := pow_le_one₀ (by linarith [h.rho_pos]) (by linarith [h.rho_le])
  exact (h.perturbation_decay F i).trans (by nlinarith [h.t0_bounds.1])

end SeparatedWidths
end
end SPLP.Window
