/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarWeights

/-! The star and box ratio values can differ, but their ordering and ties
are exactly the same under the common positive coefficient scalings. -/

namespace SPLP.Star

/-- Both denominators are positive for a positive warm coefficient and a
nonpositive projected coefficient. -/
theorem scaled_ratio_denominator {s t w p : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : 0 < w) (hp : p ≤ 0) : 0 < s * w - t * p := by
  have hsw := mul_pos hs hw
  have htp := mul_nonpos_of_nonneg_of_nonpos ht.le hp
  linarith

/-- Common positive scalings preserve the complete ratio preorder. -/
theorem scaled_ratio_le_iff {s t w₁ w₂ p₁ p₂ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hp₁ : p₁ ≤ 0) (hp₂ : p₂ ≤ 0) :
    s * w₁ / (s * w₁ - t * p₁) ≤ s * w₂ / (s * w₂ - t * p₂) ↔
      w₁ / (w₁ - p₁) ≤ w₂ / (w₂ - p₂) := by
  have hD₁ := scaled_ratio_denominator hs ht hw₁ hp₁
  have hD₂ := scaled_ratio_denominator hs ht hw₂ hp₂
  have hd₁ : 0 < w₁ - p₁ := by linarith
  have hd₂ : 0 < w₂ - p₂ := by linarith
  rw [div_le_div_iff₀ hD₁ hD₂, div_le_div_iff₀ hd₁ hd₂]
  have hfactor : s * w₂ * (s * w₁ - t * p₁) - s * w₁ * (s * w₂ - t * p₂) =
      s * t * (w₂ * (w₁ - p₁) - w₁ * (w₂ - p₂)) := by ring
  rw [← sub_nonneg, hfactor, mul_nonneg_iff_of_pos_left (mul_pos hs ht), sub_nonneg]

theorem scaled_ratio_lt_iff {s t w₁ w₂ p₁ p₂ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hp₁ : p₁ ≤ 0) (hp₂ : p₂ ≤ 0) :
    s * w₁ / (s * w₁ - t * p₁) < s * w₂ / (s * w₂ - t * p₂) ↔
      w₁ / (w₁ - p₁) < w₂ / (w₂ - p₂) := by
  rw [← not_le, scaled_ratio_le_iff hs ht hw₂ hw₁ hp₂ hp₁, not_le]

theorem scaled_ratio_eq_iff {s t w₁ w₂ p₁ p₂ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hp₁ : p₁ ≤ 0) (hp₂ : p₂ ≤ 0) :
    s * w₁ / (s * w₁ - t * p₁) = s * w₂ / (s * w₂ - t * p₂) ↔
      w₁ / (w₁ - p₁) = w₂ / (w₂ - p₂) := by
  rw [le_antisymm_iff, scaled_ratio_le_iff hs ht hw₁ hw₂ hp₁ hp₂,
    scaled_ratio_le_iff hs ht hw₂ hw₁ hp₂ hp₁, le_antisymm_iff]

end SPLP.Star
