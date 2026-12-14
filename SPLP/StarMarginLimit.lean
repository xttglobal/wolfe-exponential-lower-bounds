/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMarginReduction
import Mathlib.Analysis.SpecificLimits.Normed

/-! Normalize the first-corral formula by geometric powers before taking
limits. Only fixed-size scalar expressions enter the asymptotic argument. -/
namespace SPLP.Star
noncomputable section
open Counter Filter
open scoped Topology

def powerSum (c : ℝ) (r : ℕ) : ℝ := ∑ j ∈ Finset.range r, c ^ (j + 1)

theorem powerSum_formula {c : ℝ} (hc : c ≠ 1) (r : ℕ) :
    powerSum c r = c * (c ^ r - 1) / (c - 1) := by
  have hd : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  induction r with
  | zero => simp [powerSum]
  | succ r ih =>
    have hs : powerSum c (r + 1) = powerSum c r + c ^ (r + 1) := by
      simp [powerSum, Finset.sum_range_succ]
    rw [hs, ih, pow_succ]
    field_simp
    ring

theorem prefixWidth_powerSum (c : ℝ) (r : ℕ) :
    prefixWidth c r = r + powerSum c r := by
  simp [prefixWidth, width, powerSum, Finset.sum_add_distrib]

theorem prefixWidthSq_powerSum (c : ℝ) (r : ℕ) :
    prefixWidthSq c r = r + 2 * powerSum c r + powerSum (c ^ 2) r := by
  have hterm : ∀ j : ℕ, (width c (j + 1)) ^ 2 =
      1 + 2 * c ^ (j + 1) + (c ^ 2) ^ (j + 1) := by
    intro j
    have heq : (c ^ 2) ^ (j + 1) = (c ^ (j + 1)) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [heq]
    simp only [width]
    ring
  simp only [prefixWidthSq, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, powerSum]

theorem powerSum_normalized {c : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (r : ℕ) :
    powerSum c r / c ^ r = c / (c - 1) * (1 - 1 / c ^ r) := by
  rw [powerSum_formula hc1]
  field_simp

theorem powerSum_normalized_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun r => powerSum c r / c ^ r) atTop (𝓝 (c / (c - 1))) := by
  have hz : Tendsto (fun r : ℕ => 1 / c ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hc
  have heq : (fun r => powerSum c r / c ^ r) =
      (fun r => c / (c - 1) * (1 - 1 / c ^ r)) := by
    funext r; exact powerSum_normalized (by linarith) (by linarith) r
  rw [heq]
  simpa using (hz.const_sub 1).const_mul (c / (c - 1))

theorem prefixWidth_normalized_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun r => prefixWidth c r / c ^ r) atTop (𝓝 (c / (c - 1))) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ) / c ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hc
  simpa only [prefixWidth_powerSum, add_div, zero_add] using
    hn.add (powerSum_normalized_tendsto hc)

theorem prefixWidthSq_normalized (c : ℝ) (r : ℕ) :
    prefixWidthSq c r / (c ^ 2) ^ r =
      (r : ℝ) / (c ^ 2) ^ r +
        2 * (powerSum c r / c ^ r) * (1 / c ^ r) +
        powerSum (c ^ 2) r / (c ^ 2) ^ r := by
  rw [prefixWidthSq_powerSum]
  have heq : (c ^ 2) ^ r = c ^ r * c ^ r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_two]
  rw [heq]
  simp only [div_eq_mul_inv]
  ring

theorem prefixWidthSq_normalized_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun r => prefixWidthSq c r / (c ^ 2) ^ r)
      atTop (𝓝 (c ^ 2 / (c ^ 2 - 1))) := by
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hn : Tendsto (fun r : ℕ => (r : ℝ) / (c ^ 2) ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hc2
  have hz : Tendsto (fun r : ℕ => 1 / c ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hc
  have hs := ((powerSum_normalized_tendsto hc).const_mul 2).mul hz
  simpa only [prefixWidthSq_normalized, mul_zero, zero_add] using
    (hn.add hs).add (powerSum_normalized_tendsto hc2)

theorem firstMargin_normalized {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 0 < r) :
    firstMargin c r = 1 +
      (prefixWidth c r / c ^ r) *
        (prefixWidth c r / c ^ r - (r : ℝ) / c ^ r - 1 / c ^ r) /
          (prefixWidthSq c r / (c ^ 2) ^ r) := by
  have hQ : prefixWidthSq c r ≠ 0 := (prefixWidthSq_pos hc.le hr).ne'
  have hp : c ^ r ≠ 0 := pow_ne_zero _ hc.ne'
  have heq : (c ^ 2) ^ r = c ^ r * c ^ r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_two]
  rw [firstMargin, heq]
  field_simp

/-- The first-state margin converges for every real parameter c>1. -/
theorem firstMargin_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (firstMargin c) atTop (𝓝 (2 * c / (c - 1))) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ) / c ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hc
  have hz : Tendsto (fun r : ℕ => 1 / c ^ r) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hc
  have hD := prefixWidth_normalized_tendsto hc
  have hQ := prefixWidthSq_normalized_tendsto hc
  have hden : c ^ 2 / (c ^ 2 - 1) ≠ 0 := by
    apply ne_of_gt; exact div_pos (by positivity) (by nlinarith)
  have h := ((hD.mul ((hD.sub hn).sub hz)).div hQ hden).const_add 1
  have heq : 1 + c / (c - 1) * (c / (c - 1) - 0 - 0) /
      (c ^ 2 / (c ^ 2 - 1)) = 2 * c / (c - 1) := by
    have hc0 : c ≠ 0 := by linarith
    have hc1 : c - 1 ≠ 0 := by linarith
    have hc2 : c ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  exact (firstMargin_normalized (by linarith : 0 < c) (by omega : 0 < r)).symm

end
end SPLP.Star
