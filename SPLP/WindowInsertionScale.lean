/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowIndicatorBounds

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ} {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ}

namespace SeparatedWidths
variable (h : SeparatedWidths d e a ρ)
include h

theorem reciprocal_solve_upper (F : Rows (Fin n)) (i : Fin n) :
    F.solve (fun r => (e r)⁻¹) i ≤ (9 / 8 : ℝ) * a * ρ ^ i.val := by
  have hq (j : Fin n) : |(e j)⁻¹| ≤ a * ρ ^ j.val := by
    rw [abs_of_pos (inv_pos.mpr (h.window_pos j))]
    exact h.reciprocal_upper j
  have hs := solve_geometric F _ h.a_pos.le h.rho_pos.le h.rho_half hq i
  have hf : (1 - ρ) / (1 - 2 * ρ) ≤ (9 / 8 : ℝ) := by
    apply (div_le_iff₀ h.denominator).mpr
    linarith [h.rho_le]
  have hb := mul_le_mul_of_nonneg_left hf h.a_pos.le
  have hb' : a * (1 - ρ) / (1 - 2 * ρ) ≤ (9 / 8 : ℝ) * a := by
    simp only [div_eq_mul_inv] at hb ⊢
    nlinarith only [hb]
  exact (le_abs_self _).trans (hs.trans
    (mul_le_mul_of_nonneg_right hb' (pow_nonneg h.rho_pos.le _)))

theorem enteringWeight_positive (F : Rows (Fin n)) (W : Finset (Fin n))
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) : 0 < enteringWeight d e F W := by
  have hn := h.insertion_numerator_lower F hQ
  have hp : 0 < (3 / 8 : ℝ) * a / ρ := div_pos (mul_pos (by norm_num) h.a_pos) h.rho_pos
  exact div_pos (hp.trans_le hn) (by linarith)

theorem enteringWeight_scaled (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hmax : ∀ j ∈ W, j ≤ ν) :
    (3 / 8 : ℝ) * a ≤ enteringWeight d e F W * (ρ * (2 : ℝ) ^ (ν.val + 1)) := by
  have ht := h.enteringWeight_positive F W hQ hW
  have he : enteringWeight d e F W * (1 - gammaSum F W) =
      prefixSum d / prefixSq d - momentOne e F := div_mul_cancel₀ _ (by linarith)
  have hn := h.insertion_numerator_lower F hQ
  have hb := mul_le_mul_of_nonneg_left (gamma_sum_denominator_bound F W ν hmax) ht.le
  rw [he] at hb
  have hh := mul_le_mul_of_nonneg_right (hn.trans hb) h.rho_pos.le
  rw [div_mul_cancel₀ _ h.rho_pos.ne'] at hh
  nlinarith only [hh]

theorem enteringWeight_lower (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hmax : ∀ j ∈ W, j ≤ ν) :
    (15 / 8 : ℝ) * a * ρ ^ ν.val ≤ enteringWeight d e F W := by
  have ht := h.enteringWeight_positive F W hQ hW
  have hb := mul_le_mul_of_nonneg_right (h.enteringWeight_scaled F W ν hQ hW hmax)
    (pow_nonneg h.rho_pos.le ν.val)
  have hid : (ρ * (2 : ℝ) ^ (ν.val + 1)) * ρ ^ ν.val = 2 * ρ * (2 * ρ) ^ ν.val := by
    rw [pow_succ, mul_pow]
    ring
  have hid' : enteringWeight d e F W * (ρ * (2 : ℝ) ^ (ν.val + 1)) * ρ ^ ν.val =
      enteringWeight d e F W * (2 * ρ * (2 * ρ) ^ ν.val) := by rw [mul_assoc, hid]
  rw [hid'] at hb
  have hp : (2 * ρ) ^ ν.val ≤ 1 := pow_le_one₀ (by linarith [h.rho_pos]) (by linarith [h.rho_le])
  have hf : 2 * ρ * (2 * ρ) ^ ν.val ≤ (1 / 5 : ℝ) := by
    have hx := mul_le_mul_of_nonneg_left hp (by linarith [h.rho_pos] : 0 ≤ 2 * ρ)
    nlinarith only [hx, h.rho_le]
  have hh := mul_le_mul_of_nonneg_left hf ht.le
  nlinarith only [hb, hh]

theorem enteringWeight_lower_positive_index (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hmax : ∀ j ∈ W, j ≤ ν)
    (hν : 0 < ν.val) : (75 / 8 : ℝ) * a * ρ ^ ν.val ≤ enteringWeight d e F W := by
  have ht := h.enteringWeight_positive F W hQ hW
  have hb := mul_le_mul_of_nonneg_right (h.enteringWeight_scaled F W ν hQ hW hmax)
    (pow_nonneg h.rho_pos.le ν.val)
  have hid : (ρ * (2 : ℝ) ^ (ν.val + 1)) * ρ ^ ν.val = 2 * ρ * (2 * ρ) ^ ν.val := by
    rw [pow_succ, mul_pow]
    ring
  have hid' : enteringWeight d e F W * (ρ * (2 : ℝ) ^ (ν.val + 1)) * ρ ^ ν.val =
      enteringWeight d e F W * (2 * ρ * (2 * ρ) ^ ν.val) := by rw [mul_assoc, hid]
  rw [hid'] at hb
  have hp : (2 * ρ) ^ ν.val ≤ 2 * ρ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hν)
    rw [hm, pow_succ]
    have hx : (2 * ρ) ^ m ≤ 1 := pow_le_one₀ (by linarith [h.rho_pos]) (by linarith [h.rho_le])
    nlinarith [h.rho_pos]
  have hf : 2 * ρ * (2 * ρ) ^ ν.val ≤ (1 / 25 : ℝ) := by
    have hx := mul_le_mul_of_nonneg_left hp (by linarith [h.rho_pos] : 0 ≤ 2 * ρ)
    nlinarith [h.rho_pos, h.rho_le]
  have hh := mul_le_mul_of_nonneg_left hf ht.le
  nlinarith only [hb, hh]

end SeparatedWidths
end
end SPLP.Window
