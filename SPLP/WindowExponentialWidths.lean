/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowProjection
import SPLP.WindowConstants

namespace SPLP.Window
noncomputable section
open scoped Classical

def prefixWidths (c : ℝ) (q : ℕ) : Fin q → ℝ := fun r => Counter.width c (r.val + 1)
def windowWidths (c : ℝ) (q n : ℕ) : Fin n → ℝ := fun r => Counter.width c (q + 1 + r.val)
def widthScale (c : ℝ) (q : ℕ) : ℝ := (c ^ (q + 1))⁻¹

theorem prefixSum_widths (c : ℝ) (q : ℕ) : prefixSum (prefixWidths c q) = Counter.prefixWidth c q := by
  unfold prefixSum prefixWidths Counter.prefixWidth
  exact Fin.sum_univ_eq_sum_range (fun r => Counter.width c (r + 1)) q

theorem prefixSq_widths (c : ℝ) (q : ℕ) : prefixSq (prefixWidths c q) = Counter.prefixWidthSq c q := by
  unfold prefixSq prefixWidths Counter.prefixWidthSq
  exact Fin.sum_univ_eq_sum_range (fun r => (Counter.width c (r + 1)) ^ 2) q

theorem prefix_power_bound {c : ℝ} (hc : 3 ≤ c) (q : ℕ) :
    Counter.prefixWidth c q ≤ (7 / 3 : ℝ) * c ^ q := by
  induction q with
  | zero => norm_num [Counter.prefixWidth]
  | succ q ih =>
    have hp : 1 ≤ c ^ q := one_le_pow₀ (by linarith : (1 : ℝ) ≤ c)
    have hs : Counter.prefixWidth c (q + 1) = Counter.prefixWidth c q + (1 + c ^ (q + 1)) := by
      simp [Counter.prefixWidth, Finset.sum_range_succ, Counter.width]
    rw [hs, pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ c - 3 by linarith) (show 0 ≤ c ^ q by positivity)]

theorem prefix_sq_le_last (c : ℝ) (hc : 1 ≤ c) (q : ℕ) :
    prefixSq (prefixWidths c q) ≤ Counter.width c q * prefixSum (prefixWidths c q) := by
  unfold prefixSq prefixSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have h := Counter.width_mono hc (show r.val + 1 ≤ q by omega)
  have hp := Counter.width_pos (show 0 ≤ c by linarith) (r.val + 1)
  change (Counter.width c (r.val + 1)) ^ 2 ≤ Counter.width c q * Counter.width c (r.val + 1)
  nlinarith

theorem widthScale_pos {c : ℝ} (hc : 0 < c) (q : ℕ) : 0 < widthScale c q := inv_pos.mpr (pow_pos hc _)

theorem widthScale_le_inv {c : ℝ} (hc : 1 ≤ c) (q : ℕ) : widthScale c q ≤ c⁻¹ := by
  apply inv_anti₀ (by linarith : (0 : ℝ) < c)
  simpa using pow_le_pow_right₀ hc (show 1 ≤ q + 1 by omega)

theorem normalized_power (c : ℝ) (q r : ℕ) :
    (c ^ (q + 1 + r))⁻¹ = widthScale c q * (c⁻¹) ^ r := by
  simp [widthScale, pow_add, inv_pow] <;> ring

theorem reciprocal_width_bounds {c : ℝ} (hc : 1 < c) {r : ℕ} (hr : 1 ≤ r) :
    (1 - c⁻¹) * (c ^ r)⁻¹ ≤ (Counter.width c r)⁻¹ ∧
    (Counter.width c r)⁻¹ ≤ (c ^ r)⁻¹ := by
  have hc0 : 0 < c := by linarith
  have hp : 0 < c ^ r := pow_pos hc0 _
  have ht : 0 < (c ^ r)⁻¹ := inv_pos.mpr hp
  have hρ : 0 < c⁻¹ := inv_pos.mpr hc0
  have htle : (c ^ r)⁻¹ ≤ c⁻¹ := by
    apply inv_anti₀ hc0
    simpa using pow_le_pow_right₀ hc.le hr
  have hid : (Counter.width c r)⁻¹ = (c ^ r)⁻¹ / (1 + (c ^ r)⁻¹) := by
    unfold Counter.width
    field_simp <;> ring
  have hsmall : 1 - c⁻¹ ≤ 1 / (1 + (c ^ r)⁻¹) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hρ.le ht.le]
  constructor
  · rw [hid, div_eq_mul_inv, mul_comm ((c ^ r)⁻¹)]
    simpa only [one_div] using mul_le_mul_of_nonneg_right hsmall ht.le
  · exact inv_anti₀ hp (by unfold Counter.width; linarith)

theorem window_reciprocal_bounds {c : ℝ} (hc : 1 < c) (q n : ℕ) (i : Fin n) :
    (1 - c⁻¹) * (widthScale c q * (c⁻¹) ^ i.val) ≤ (windowWidths c q n i)⁻¹ ∧
    (windowWidths c q n i)⁻¹ ≤ widthScale c q * (c⁻¹) ^ i.val := by
  simpa only [windowWidths, normalized_power] using
    reciprocal_width_bounds hc (r := q + 1 + i.val) (by omega)

theorem last_width_normalized {c : ℝ} (hc : 1 ≤ c) (q : ℕ) :
    Counter.width c q * widthScale c q ≤ 2 * c⁻¹ := by
  have hc0 : c ≠ 0 := by linarith
  have hp : 1 ≤ c ^ q := one_le_pow₀ hc
  have hinv : (c ^ q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hid : Counter.width c q * widthScale c q = (1 + (c ^ q)⁻¹) * c⁻¹ := by
    unfold Counter.width widthScale
    rw [pow_succ]
    field_simp
    ring
  rw [hid]
  have hcpos : 0 ≤ c⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hinv hcpos]

theorem prefix_coordinate_normalized {c : ℝ} (hc : 1 ≤ c) (q : ℕ) (i : Fin q) :
    prefixWidths c q i * widthScale c q ≤ 2 * c⁻¹ := by
  have h := Counter.width_mono hc (show i.val + 1 ≤ q by omega)
  exact (mul_le_mul_of_nonneg_right h (widthScale_pos (by linarith) q).le).trans (last_width_normalized hc q)

theorem prefix_sum_normalized {c : ℝ} (hc : 3 ≤ c) (q : ℕ) :
    prefixSum (prefixWidths c q) * widthScale c q ≤ (7 / 3 : ℝ) * c⁻¹ := by
  rw [prefixSum_widths]
  have h := mul_le_mul_of_nonneg_right (prefix_power_bound hc q) (widthScale_pos (by linarith) q).le
  have hid : ((7 / 3 : ℝ) * c ^ q) * widthScale c q = (7 / 3 : ℝ) * c⁻¹ := by
    unfold widthScale
    rw [pow_succ]
    field_simp
  exact h.trans_eq hid

theorem prefix_square_normalized {c : ℝ} (hc : 3 ≤ c) (q : ℕ) :
    prefixSq (prefixWidths c q) * widthScale c q ≤ 2 * c⁻¹ * prefixSum (prefixWidths c q) := by
  have hD : 0 ≤ prefixSum (prefixWidths c q) :=
    Finset.sum_nonneg (fun i _ => (Counter.width_pos (by linarith : (0 : ℝ) ≤ c) _).le)
  have h := mul_le_mul_of_nonneg_right (prefix_sq_le_last c (by linarith) q)
    (widthScale_pos (c := c) (by linarith) q).le
  have h' := mul_le_mul_of_nonneg_right (last_width_normalized (by linarith : (1 : ℝ) ≤ c) q) hD
  nlinarith only [h, h']

end
end SPLP.Window
