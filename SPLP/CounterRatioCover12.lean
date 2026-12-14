/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioLeaves12
import SPLP.CounterRatioIndicator

/- Generated symbolic sum bridges and exhaustive prefix/index cover.
   No counter-state enumeration or additional assumptions. -/
namespace SPLP.RatioCertificate
open Counter
noncomputable section

namespace K12Q1R3L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 3 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 3 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 2 1 = (a w : ℝ)/10 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 2 2 = (b w : ℝ)/10^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 4 12 1 = (t w : ℝ)/54657738040640279513493511700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 4 12 2 = (u w : ℝ)/54657738040640279513493511700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 3 = 28 := by norm_num [width]
  have hid : intervalRatio 12 1 3 w = splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/54657738040640279513493511700) ((u w : ℝ)/54657738040640279513493511700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R3L0

theorem interval_pair12_q1_r3 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 3 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 3 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R3L0.interval_component_bound w h

namespace K12Q1R4L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 4 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 4 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 3 1 = (a w : ℝ)/140 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 3 2 = (b w : ℝ)/140^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 5 12 1 = (t w : ℝ)/54657738040640279513493511700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 5 12 2 = (u w : ℝ)/54657738040640279513493511700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 4 = 82 := by norm_num [width]
  have hid : intervalRatio 12 1 4 w = splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/54657738040640279513493511700) ((u w : ℝ)/54657738040640279513493511700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R4L0

theorem interval_pair12_q1_r4 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 4 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 4 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R4L0.interval_component_bound w h

namespace K12Q1R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 5 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 4 1 = (a w : ℝ)/5740 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 4 2 = (b w : ℝ)/5740^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 12 1 = (t w : ℝ)/896028492469512778909729700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 12 2 = (u w : ℝ)/896028492469512778909729700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 12 1 5 w = splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/896028492469512778909729700) ((u w : ℝ)/896028492469512778909729700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R5L0

theorem interval_pair12_q1_r5 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 5 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R5L0.interval_component_bound w h

namespace K12Q1R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 6 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 5 1 = (a w : ℝ)/350140 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 5 2 = (b w : ℝ)/350140^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 12 1 = (t w : ℝ)/12274362910541270943968900 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 12 2 = (u w : ℝ)/12274362910541270943968900^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 12 1 6 w = splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/12274362910541270943968900) ((u w : ℝ)/12274362910541270943968900^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R6L0

theorem interval_pair12_q1_r6 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 6 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R6L0.interval_component_bound w h

namespace K12Q1R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 7 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 6 1 = (a w : ℝ)/25560220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 6 2 = (b w : ℝ)/25560220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 12 1 = (t w : ℝ)/22439420311775632438700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 12 2 = (u w : ℝ)/22439420311775632438700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 12 1 7 w = splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/22439420311775632438700) ((u w : ℝ)/22439420311775632438700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R7L0

theorem interval_pair12_q1_r7 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 7 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R7L0.interval_component_bound w h

namespace K12Q1R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 7 1 = (a w : ℝ)/13981440340 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 7 2 = (b w : ℝ)/13981440340^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 1 8 w = splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R8L0

theorem interval_pair12_q1_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R8L0.interval_component_bound w h

namespace K12Q1R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 8 1 = (a w : ℝ)/45873105755540 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 8 2 = (b w : ℝ)/45873105755540^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 1 9 w = splitCorrectionRatio 4 16 19684 ((a w : ℝ)/45873105755540) ((b w : ℝ)/45873105755540^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R9L0

theorem interval_pair12_q1_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R9L0.interval_component_bound w h

namespace K12Q1R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 9 1 = (a w : ℝ)/32248793346144620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 9 2 = (b w : ℝ)/32248793346144620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 1 10 w = splitCorrectionRatio 4 16 59050 ((a w : ℝ)/32248793346144620) ((b w : ℝ)/32248793346144620^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R10L0

theorem interval_pair12_q1_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R10L0.interval_component_bound w h

namespace K12Q1R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 10 1 = (a w : ℝ)/190429124708983981100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 10 2 = (b w : ℝ)/190429124708983981100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 1 11 w = splitCorrectionRatio 4 16 177148 ((a w : ℝ)/190429124708983981100) ((b w : ℝ)/190429124708983981100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R11L0

theorem interval_pair12_q1_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R11L0.interval_component_bound w h

namespace K12Q1R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 1 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 11 1 = (a w : ℝ)/8433534645986773570975700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 11 2 = (b w : ℝ)/8433534645986773570975700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 1 12 w = splitCorrectionRatio 4 16 531442 ((a w : ℝ)/8433534645986773570975700) ((b w : ℝ)/8433534645986773570975700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q1R12L0

theorem interval_pair12_q1_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 1 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 1 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q1R12L0.interval_component_bound w h

namespace K12Q2R4L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 4 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 4 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 3 1 = (a w : ℝ)/28 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 3 2 = (b w : ℝ)/28^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 5 12 1 = (t w : ℝ)/54657738040640279513493511700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 5 12 2 = (u w : ℝ)/54657738040640279513493511700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 4 = 82 := by norm_num [width]
  have hid : intervalRatio 12 2 4 w = splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/54657738040640279513493511700) ((u w : ℝ)/54657738040640279513493511700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R4L0

theorem interval_pair12_q2_r4 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 4 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 4 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R4L0.interval_component_bound w h

namespace K12Q2R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 5 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 4 1 = (a w : ℝ)/1148 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 4 2 = (b w : ℝ)/1148^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 12 1 = (t w : ℝ)/896028492469512778909729700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 12 2 = (u w : ℝ)/896028492469512778909729700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 12 2 5 w = splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/896028492469512778909729700) ((u w : ℝ)/896028492469512778909729700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R5L0

theorem interval_pair12_q2_r5 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 5 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R5L0.interval_component_bound w h

namespace K12Q2R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 6 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 5 1 = (a w : ℝ)/70028 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 5 2 = (b w : ℝ)/70028^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 12 1 = (t w : ℝ)/12274362910541270943968900 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 12 2 = (u w : ℝ)/12274362910541270943968900^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 12 2 6 w = splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/12274362910541270943968900) ((u w : ℝ)/12274362910541270943968900^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R6L0

theorem interval_pair12_q2_r6 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 6 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R6L0.interval_component_bound w h

namespace K12Q2R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 7 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 6 1 = (a w : ℝ)/25560220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 6 2 = (b w : ℝ)/25560220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 12 1 = (t w : ℝ)/22439420311775632438700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 12 2 = (u w : ℝ)/22439420311775632438700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 12 2 7 w = splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/22439420311775632438700) ((u w : ℝ)/22439420311775632438700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R7L0

theorem interval_pair12_q2_r7 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 7 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R7L0.interval_component_bound w h

namespace K12Q2R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 7 1 = (a w : ℝ)/13981440340 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 7 2 = (b w : ℝ)/13981440340^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 2 8 w = splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R8L0

theorem interval_pair12_q2_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R8L0.interval_component_bound w h

namespace K12Q2R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 8 1 = (a w : ℝ)/45873105755540 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 8 2 = (b w : ℝ)/45873105755540^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 2 9 w = splitCorrectionRatio 14 116 19684 ((a w : ℝ)/45873105755540) ((b w : ℝ)/45873105755540^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R9L0

theorem interval_pair12_q2_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R9L0.interval_component_bound w h

namespace K12Q2R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 9 1 = (a w : ℝ)/32248793346144620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 9 2 = (b w : ℝ)/32248793346144620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 2 10 w = splitCorrectionRatio 14 116 59050 ((a w : ℝ)/32248793346144620) ((b w : ℝ)/32248793346144620^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R10L0

theorem interval_pair12_q2_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R10L0.interval_component_bound w h

namespace K12Q2R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/4644612797780097100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/4644612797780097100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/4644612797780097100) ((b w : ℝ)/4644612797780097100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L0

namespace K12Q2R11L1
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 1)
    (hbit5 : w 5 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/3121788929655475100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4, hbit5] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/3121788929655475100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4, hbit5] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4, hbit5] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4, hbit5] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/3121788929655475100) ((b w : ℝ)/3121788929655475100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L1

namespace K12Q2R11L2
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 1)
    (hbit5 : w 5 = 1)
    (hbit6 : w 6 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/2608618146698410700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4, hbit5, hbit6] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/2608618146698410700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4, hbit5, hbit6] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4, hbit5, hbit6] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4, hbit5, hbit6] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/2608618146698410700) ((b w : ℝ)/2608618146698410700^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L2

namespace K12Q2R11L3
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 1)
    (hbit5 : w 5 = 1)
    (hbit6 : w 6 = 1)
    (hbit7 : w 7 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/348133683197411300 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4, hbit5, hbit6, hbit7] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/348133683197411300^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4, hbit5, hbit6, hbit7] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4, hbit5, hbit6, hbit7] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4, hbit5, hbit6, hbit7] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/348133683197411300) ((b w : ℝ)/348133683197411300^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L3

namespace K12Q2R11L4
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 1)
    (hbit5 : w 5 = 1)
    (hbit6 : w 6 = 1)
    (hbit7 : w 7 = 1)
    (hbit9 : w 9 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/270880689486463700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/270880689486463700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/270880689486463700) ((b w : ℝ)/270880689486463700^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L4

namespace K12Q2R11L5
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w)
    (hbit4 : w 4 = 1)
    (hbit5 : w 5 = 1)
    (hbit6 : w 6 = 1)
    (hbit7 : w 7 = 1)
    (hbit9 : w 9 = 1)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 10 1 = (a w : ℝ)/190429124708983981100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hb : intervalMoment w 3 10 2 = (b w : ℝ)/190429124708983981100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit4, hbit5, hbit6, hbit7, hbit9] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 2 11 w = splitCorrectionRatio 14 116 177148 ((a w : ℝ)/190429124708983981100) ((b w : ℝ)/190429124708983981100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R11L5

theorem interval_pair12_q2_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 11 w ∧ componentBits z ≤ 241 := by
  rcases h.binary 4 with hbit4 | hbit4
  ·
    exact K12Q2R11L0.interval_component_bound w h hbit4
  ·
    rcases h.binary 5 with hbit5 | hbit5
    ·
      exact K12Q2R11L1.interval_component_bound w h hbit4 hbit5
    ·
      rcases h.binary 6 with hbit6 | hbit6
      ·
        exact K12Q2R11L2.interval_component_bound w h hbit4 hbit5 hbit6
      ·
        rcases h.binary 7 with hbit7 | hbit7
        ·
          exact K12Q2R11L3.interval_component_bound w h hbit4 hbit5 hbit6 hbit7
        ·
          rcases h.binary 9 with hbit9 | hbit9
          ·
            exact K12Q2R11L4.interval_component_bound w h hbit4 hbit5 hbit6 hbit7 hbit9
          ·
            exact K12Q2R11L5.interval_component_bound w h hbit4 hbit5 hbit6 hbit7 hbit9

namespace K12Q2R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 2 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 11 1 = (a w : ℝ)/8433534645986773570975700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 11 2 = (b w : ℝ)/8433534645986773570975700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 2 12 w = splitCorrectionRatio 14 116 531442 ((a w : ℝ)/8433534645986773570975700) ((b w : ℝ)/8433534645986773570975700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q2R12L0

theorem interval_pair12_q2_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 2 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 2 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q2R12L0.interval_component_bound w h

namespace K12Q3R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 5 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 4 1 = (a w : ℝ)/82 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 4 2 = (b w : ℝ)/82^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 12 1 = (t w : ℝ)/896028492469512778909729700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 12 2 = (u w : ℝ)/896028492469512778909729700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 12 3 5 w = splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/896028492469512778909729700) ((u w : ℝ)/896028492469512778909729700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R5L0

theorem interval_pair12_q3_r5 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 5 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R5L0.interval_component_bound w h

namespace K12Q3R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 6 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 5 1 = (a w : ℝ)/10004 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 5 2 = (b w : ℝ)/10004^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 12 1 = (t w : ℝ)/12274362910541270943968900 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 12 2 = (u w : ℝ)/12274362910541270943968900^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 12 3 6 w = splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/12274362910541270943968900) ((u w : ℝ)/12274362910541270943968900^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R6L0

theorem interval_pair12_q3_r6 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 6 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R6L0.interval_component_bound w h

namespace K12Q3R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 7 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 6 1 = (a w : ℝ)/3651460 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 6 2 = (b w : ℝ)/3651460^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 12 1 = (t w : ℝ)/22439420311775632438700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 12 2 = (u w : ℝ)/22439420311775632438700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 12 3 7 w = splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/22439420311775632438700) ((u w : ℝ)/22439420311775632438700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R7L0

theorem interval_pair12_q3_r7 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 7 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R7L0.interval_component_bound w h

namespace K12Q3R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 7 1 = (a w : ℝ)/1997348620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 7 2 = (b w : ℝ)/1997348620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 3 8 w = splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R8L0

theorem interval_pair12_q3_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R8L0.interval_component_bound w h

namespace K12Q3R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 8 1 = (a w : ℝ)/6553300822220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 8 2 = (b w : ℝ)/6553300822220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 3 9 w = splitCorrectionRatio 42 900 19684 ((a w : ℝ)/6553300822220) ((b w : ℝ)/6553300822220^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R9L0

theorem interval_pair12_q3_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R9L0.interval_component_bound w h

namespace K12Q3R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 9 1 = (a w : ℝ)/32248793346144620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 9 2 = (b w : ℝ)/32248793346144620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 3 10 w = splitCorrectionRatio 42 900 59050 ((a w : ℝ)/32248793346144620) ((b w : ℝ)/32248793346144620^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R10L0

theorem interval_pair12_q3_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R10L0.interval_component_bound w h

namespace K12Q3R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 10 1 = (a w : ℝ)/190429124708983981100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 10 2 = (b w : ℝ)/190429124708983981100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 3 11 w = splitCorrectionRatio 42 900 177148 ((a w : ℝ)/190429124708983981100) ((b w : ℝ)/190429124708983981100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R11L0

theorem interval_pair12_q3_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R11L0.interval_component_bound w h

namespace K12Q3R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 3 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 11 1 = (a w : ℝ)/8433534645986773570975700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 11 2 = (b w : ℝ)/8433534645986773570975700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 3 12 w = splitCorrectionRatio 42 900 531442 ((a w : ℝ)/8433534645986773570975700) ((b w : ℝ)/8433534645986773570975700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q3R12L0

theorem interval_pair12_q3_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 3 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 3 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q3R12L0.interval_component_bound w h

namespace K12Q4R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 6 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 5 1 = (a w : ℝ)/244 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 5 2 = (b w : ℝ)/244^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 12 1 = (t w : ℝ)/12274362910541270943968900 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 12 2 = (u w : ℝ)/12274362910541270943968900^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 12 4 6 w = splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/12274362910541270943968900) ((u w : ℝ)/12274362910541270943968900^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R6L0

theorem interval_pair12_q4_r6 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 6 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R6L0.interval_component_bound w h

namespace K12Q4R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 7 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 6 1 = (a w : ℝ)/89060 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 6 2 = (b w : ℝ)/89060^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 12 1 = (t w : ℝ)/22439420311775632438700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 12 2 = (u w : ℝ)/22439420311775632438700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 12 4 7 w = splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/22439420311775632438700) ((u w : ℝ)/22439420311775632438700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R7L0

theorem interval_pair12_q4_r7 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 7 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R7L0.interval_component_bound w h

namespace K12Q4R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 7 1 = (a w : ℝ)/48715820 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 7 2 = (b w : ℝ)/48715820^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 4 8 w = splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R8L0

theorem interval_pair12_q4_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R8L0.interval_component_bound w h

namespace K12Q4R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 8 1 = (a w : ℝ)/159836605420 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 8 2 = (b w : ℝ)/159836605420^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 4 9 w = splitCorrectionRatio 124 7624 19684 ((a w : ℝ)/159836605420) ((b w : ℝ)/159836605420^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R9L0

theorem interval_pair12_q4_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R9L0.interval_component_bound w h

namespace K12Q4R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 9 1 = (a w : ℝ)/786555935271820 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 9 2 = (b w : ℝ)/786555935271820^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 4 10 w = splitCorrectionRatio 124 7624 59050 ((a w : ℝ)/786555935271820) ((b w : ℝ)/786555935271820^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R10L0

theorem interval_pair12_q4_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R10L0.interval_component_bound w h

namespace K12Q4R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 10 1 = (a w : ℝ)/4644612797780097100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 10 2 = (b w : ℝ)/4644612797780097100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 4 11 w = splitCorrectionRatio 124 7624 177148 ((a w : ℝ)/4644612797780097100) ((b w : ℝ)/4644612797780097100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R11L0

theorem interval_pair12_q4_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R11L0.interval_component_bound w h

namespace K12Q4R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 4 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 11 1 = (a w : ℝ)/205695966975287160267700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 11 2 = (b w : ℝ)/205695966975287160267700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 4 12 w = splitCorrectionRatio 124 7624 531442 ((a w : ℝ)/205695966975287160267700) ((b w : ℝ)/205695966975287160267700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q4R12L0

theorem interval_pair12_q4_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 4 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 4 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q4R12L0.interval_component_bound w h

namespace K12Q5R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 7 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 6 1 = (a w : ℝ)/730 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 6 2 = (b w : ℝ)/730^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 12 1 = (t w : ℝ)/22439420311775632438700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 12 2 = (u w : ℝ)/22439420311775632438700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 12 5 7 w = splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/22439420311775632438700) ((u w : ℝ)/22439420311775632438700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R7L0

theorem interval_pair12_q5_r7 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 7 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R7L0.interval_component_bound w h

namespace K12Q5R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 7 1 = (a w : ℝ)/798620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 7 2 = (b w : ℝ)/798620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 5 8 w = splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R8L0

theorem interval_pair12_q5_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R8L0.interval_component_bound w h

namespace K12Q5R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 8 1 = (a w : ℝ)/2620272220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 8 2 = (b w : ℝ)/2620272220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 5 9 w = splitCorrectionRatio 368 67160 19684 ((a w : ℝ)/2620272220) ((b w : ℝ)/2620272220^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R9L0

theorem interval_pair12_q5_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R9L0.interval_component_bound w h

namespace K12Q5R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 9 1 = (a w : ℝ)/12894359594620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 9 2 = (b w : ℝ)/12894359594620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 5 10 w = splitCorrectionRatio 368 67160 59050 ((a w : ℝ)/12894359594620) ((b w : ℝ)/12894359594620^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R10L0

theorem interval_pair12_q5_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R10L0.interval_component_bound w h

namespace K12Q5R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 10 1 = (a w : ℝ)/76141193406231100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 10 2 = (b w : ℝ)/76141193406231100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 5 11 w = splitCorrectionRatio 368 67160 177148 ((a w : ℝ)/76141193406231100) ((b w : ℝ)/76141193406231100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R11L0

theorem interval_pair12_q5_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R11L0.interval_component_bound w h

namespace K12Q5R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 5 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 11 1 = (a w : ℝ)/3372065032381756725700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 11 2 = (b w : ℝ)/3372065032381756725700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 5 12 w = splitCorrectionRatio 368 67160 531442 ((a w : ℝ)/3372065032381756725700) ((b w : ℝ)/3372065032381756725700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q5R12L0

theorem interval_pair12_q5_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 5 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 5 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q5R12L0.interval_component_bound w h

namespace K12Q6R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 6 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 8 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 7 1 = (a w : ℝ)/2188 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 7 2 = (b w : ℝ)/2188^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 12 1 = (t w : ℝ)/6839201557993182700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 12 2 = (u w : ℝ)/6839201557993182700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 12 6 8 w = splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) ((t w : ℝ)/6839201557993182700) ((u w : ℝ)/6839201557993182700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q6R8L0

theorem interval_pair12_q6_r8 (w : ℕ → ℤ) (h : IntervalCandidate 12 6 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 8 w ∧ componentBits z ≤ 241 := by
  exact K12Q6R8L0.interval_component_bound w h

namespace K12Q6R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 6 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 8 1 = (a w : ℝ)/7178828 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 8 2 = (b w : ℝ)/7178828^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 6 9 w = splitCorrectionRatio 1098 600060 19684 ((a w : ℝ)/7178828) ((b w : ℝ)/7178828^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q6R9L0

theorem interval_pair12_q6_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 6 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q6R9L0.interval_component_bound w h

namespace K12Q6R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 6 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 9 1 = (a w : ℝ)/35327012588 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 9 2 = (b w : ℝ)/35327012588^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 6 10 w = splitCorrectionRatio 1098 600060 59050 ((a w : ℝ)/35327012588) ((b w : ℝ)/35327012588^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q6R10L0

theorem interval_pair12_q6_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 6 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q6R10L0.interval_component_bound w h

namespace K12Q6R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 6 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 10 1 = (a w : ℝ)/1043030046660700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 10 2 = (b w : ℝ)/1043030046660700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 6 11 w = splitCorrectionRatio 1098 600060 177148 ((a w : ℝ)/1043030046660700) ((b w : ℝ)/1043030046660700^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q6R11L0

theorem interval_pair12_q6_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 6 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q6R11L0.interval_component_bound w h

namespace K12Q6R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 6 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 11 1 = (a w : ℝ)/46192671676462420900 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 11 2 = (b w : ℝ)/46192671676462420900^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 6 12 w = splitCorrectionRatio 1098 600060 531442 ((a w : ℝ)/46192671676462420900) ((b w : ℝ)/46192671676462420900^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q6R12L0

theorem interval_pair12_q6_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 6 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 6 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q6R12L0.interval_component_bound w h

namespace K12Q7R9L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 7 9 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 9 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 8 = 1 := h.first
  have ha : intervalMoment w 8 8 1 = (a w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 8 8 2 = (b w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 10 12 1 = (t w : ℝ)/1389799137978700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 10 12 2 = (u w : ℝ)/1389799137978700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 7 = 3286 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 7 = 5387404 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 9 = 19684 := by norm_num [width]
  have hid : intervalRatio 12 7 9 w = splitCorrectionRatio 3286 5387404 19684 ((a w : ℝ)/6562) ((b w : ℝ)/6562^2) ((t w : ℝ)/1389799137978700) ((u w : ℝ)/1389799137978700^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q7R9L0

theorem interval_pair12_q7_r9 (w : ℕ → ℤ) (h : IntervalCandidate 12 7 9 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 9 w ∧ componentBits z ≤ 241 := by
  exact K12Q7R9L0.interval_component_bound w h

namespace K12Q7R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 7 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 8 = 1 := h.first
  have ha : intervalMoment w 8 9 1 = (a w : ℝ)/64583204 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 8 9 2 = (b w : ℝ)/64583204^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 7 = 3286 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 7 = 5387404 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 7 10 w = splitCorrectionRatio 3286 5387404 59050 ((a w : ℝ)/64583204) ((b w : ℝ)/64583204^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q7R10L0

theorem interval_pair12_q7_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 7 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q7R10L0.interval_component_bound w h

namespace K12Q7R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 7 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 8 = 1 := h.first
  have ha : intervalMoment w 8 10 1 = (a w : ℝ)/1906819098100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 8 10 2 = (b w : ℝ)/1906819098100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 7 = 3286 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 7 = 5387404 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 7 11 w = splitCorrectionRatio 3286 5387404 177148 ((a w : ℝ)/1906819098100) ((b w : ℝ)/1906819098100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q7R11L0

theorem interval_pair12_q7_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 7 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q7R11L0.interval_component_bound w h

namespace K12Q7R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 7 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 8 = 1 := h.first
  have ha : intervalMoment w 8 11 1 = (a w : ℝ)/84447297397554700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 8 11 2 = (b w : ℝ)/84447297397554700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 7 = 3286 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 7 = 5387404 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 7 12 w = splitCorrectionRatio 3286 5387404 531442 ((a w : ℝ)/84447297397554700) ((b w : ℝ)/84447297397554700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q7R12L0

theorem interval_pair12_q7_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 7 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 7 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q7R12L0.interval_component_bound w h

namespace K12Q8R10L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 8 10 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 10 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 9 = 1 := h.first
  have ha : intervalMoment w 9 9 1 = (a w : ℝ)/19684 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 9 9 2 = (b w : ℝ)/19684^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 11 12 1 = (t w : ℝ)/47071943708 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 11 12 2 = (u w : ℝ)/47071943708^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 8 = 9848 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 8 = 48447248 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 10 = 59050 := by norm_num [width]
  have hid : intervalRatio 12 8 10 w = splitCorrectionRatio 9848 48447248 59050 ((a w : ℝ)/19684) ((b w : ℝ)/19684^2) ((t w : ℝ)/47071943708) ((u w : ℝ)/47071943708^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q8R10L0

theorem interval_pair12_q8_r10 (w : ℕ → ℤ) (h : IntervalCandidate 12 8 10 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 10 w ∧ componentBits z ≤ 241 := by
  exact K12Q8R10L0.interval_component_bound w h

namespace K12Q8R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 8 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 9 = 1 := h.first
  have ha : intervalMoment w 9 10 1 = (a w : ℝ)/581170100 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 9 10 2 = (b w : ℝ)/581170100^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 8 = 9848 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 8 = 48447248 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 8 11 w = splitCorrectionRatio 9848 48447248 177148 ((a w : ℝ)/581170100) ((b w : ℝ)/581170100^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q8R11L0

theorem interval_pair12_q8_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 8 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q8R11L0.interval_component_bound w h

namespace K12Q8R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 8 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 9 = 1 := h.first
  have ha : intervalMoment w 9 11 1 = (a w : ℝ)/25738280218700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 9 11 2 = (b w : ℝ)/25738280218700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 8 = 9848 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 8 = 48447248 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 8 12 w = splitCorrectionRatio 9848 48447248 531442 ((a w : ℝ)/25738280218700) ((b w : ℝ)/25738280218700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q8R12L0

theorem interval_pair12_q8_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 8 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 8 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q8R12L0.interval_component_bound w h

namespace K12Q9R11L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 9 11 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 9 11 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 10 = 1 := h.first
  have ha : intervalMoment w 10 10 1 = (a w : ℝ)/59050 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 10 10 2 = (b w : ℝ)/59050^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 12 12 1 = (t w : ℝ)/531442 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 12 12 2 = (u w : ℝ)/531442^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 9 = 29532 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 9 = 435907104 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 11 = 177148 := by norm_num [width]
  have hid : intervalRatio 12 9 11 w = splitCorrectionRatio 29532 435907104 177148 ((a w : ℝ)/59050) ((b w : ℝ)/59050^2) ((t w : ℝ)/531442) ((u w : ℝ)/531442^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q9R11L0

theorem interval_pair12_q9_r11 (w : ℕ → ℤ) (h : IntervalCandidate 12 9 11 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 9 11 w ∧ componentBits z ≤ 241 := by
  exact K12Q9R11L0.interval_component_bound w h

namespace K12Q9R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 9 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 9 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 10 = 1 := h.first
  have ha : intervalMoment w 10 11 1 = (a w : ℝ)/5230294700 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 10 11 2 = (b w : ℝ)/5230294700^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 9 = 29532 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 9 = 435907104 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 9 12 w = splitCorrectionRatio 29532 435907104 531442 ((a w : ℝ)/5230294700) ((b w : ℝ)/5230294700^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q9R12L0

theorem interval_pair12_q9_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 9 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 9 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q9R12L0.interval_component_bound w h

namespace K12Q10R12L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 12 10 12 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 12 10 12 w ∧ componentBits z ≤ 241 := by
  have hfirst : w 11 = 1 := h.first
  have ha : intervalMoment w 11 11 1 = (a w : ℝ)/177148 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 11 11 2 = (b w : ℝ)/177148^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 13 12 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 13 12 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 10 = 88582 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 10 = 3922809604 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 12 = 531442 := by norm_num [width]
  have hid : intervalRatio 12 10 12 w = splitCorrectionRatio 88582 3922809604 531442 ((a w : ℝ)/177148) ((b w : ℝ)/177148^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K12Q10R12L0

theorem interval_pair12_q10_r12 (w : ℕ → ℤ) (h : IntervalCandidate 12 10 12 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 10 12 w ∧ componentBits z ≤ 241 := by
  exact K12Q10R12L0.interval_component_bound w h

theorem interval_cover12 (q r : ℕ) (w : ℕ → ℤ) (h : IntervalCandidate 12 q r w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 12 q r w ∧ componentBits z ≤ 241 := by
  have hq := h.prefix_pos
  have hqr := h.after_prefix
  have hr := h.index_le
  have hqmax : q ≤ 10 := by omega
  interval_cases q
  · interval_cases r
    · exact interval_pair12_q1_r3 w h
    · exact interval_pair12_q1_r4 w h
    · exact interval_pair12_q1_r5 w h
    · exact interval_pair12_q1_r6 w h
    · exact interval_pair12_q1_r7 w h
    · exact interval_pair12_q1_r8 w h
    · exact interval_pair12_q1_r9 w h
    · exact interval_pair12_q1_r10 w h
    · exact interval_pair12_q1_r11 w h
    · exact interval_pair12_q1_r12 w h
  · interval_cases r
    · exact interval_pair12_q2_r4 w h
    · exact interval_pair12_q2_r5 w h
    · exact interval_pair12_q2_r6 w h
    · exact interval_pair12_q2_r7 w h
    · exact interval_pair12_q2_r8 w h
    · exact interval_pair12_q2_r9 w h
    · exact interval_pair12_q2_r10 w h
    · exact interval_pair12_q2_r11 w h
    · exact interval_pair12_q2_r12 w h
  · interval_cases r
    · exact interval_pair12_q3_r5 w h
    · exact interval_pair12_q3_r6 w h
    · exact interval_pair12_q3_r7 w h
    · exact interval_pair12_q3_r8 w h
    · exact interval_pair12_q3_r9 w h
    · exact interval_pair12_q3_r10 w h
    · exact interval_pair12_q3_r11 w h
    · exact interval_pair12_q3_r12 w h
  · interval_cases r
    · exact interval_pair12_q4_r6 w h
    · exact interval_pair12_q4_r7 w h
    · exact interval_pair12_q4_r8 w h
    · exact interval_pair12_q4_r9 w h
    · exact interval_pair12_q4_r10 w h
    · exact interval_pair12_q4_r11 w h
    · exact interval_pair12_q4_r12 w h
  · interval_cases r
    · exact interval_pair12_q5_r7 w h
    · exact interval_pair12_q5_r8 w h
    · exact interval_pair12_q5_r9 w h
    · exact interval_pair12_q5_r10 w h
    · exact interval_pair12_q5_r11 w h
    · exact interval_pair12_q5_r12 w h
  · interval_cases r
    · exact interval_pair12_q6_r8 w h
    · exact interval_pair12_q6_r9 w h
    · exact interval_pair12_q6_r10 w h
    · exact interval_pair12_q6_r11 w h
    · exact interval_pair12_q6_r12 w h
  · interval_cases r
    · exact interval_pair12_q7_r9 w h
    · exact interval_pair12_q7_r10 w h
    · exact interval_pair12_q7_r11 w h
    · exact interval_pair12_q7_r12 w h
  · interval_cases r
    · exact interval_pair12_q8_r10 w h
    · exact interval_pair12_q8_r11 w h
    · exact interval_pair12_q8_r12 w h
  · interval_cases r
    · exact interval_pair12_q9_r11 w h
    · exact interval_pair12_q9_r12 w h
  · interval_cases r
    · exact interval_pair12_q10_r12 w h

theorem actual_ratio12_component_bound {m : ℕ} (hm : m < 2^11)
    {r : Fin 12} (hr : r ∈ corralIndices 11 m) (hrB : r ∉ ones 11 m) :
    ∃ z : ℚ, (z : ℝ) = correctionRatio 3 11 m r ∧ componentBits z ≤ 241 := by
  rw [correctionRatio_interval hm hr hrB]
  exact interval_cover12 _ _ _ (actual_interval_candidate hm hr hrB)

theorem actual_warm_ratio12_component_bound {m : ℕ} (hm : m < 2^11)
    (j : {j : Fin 12 // j ∈ corralIndices 11 m}) (hj : j.val ∉ ones 11 m) :
    ∃ z : ℚ, (z : ℝ) = warmWeights 3 11 m (some (some j)) /
      (warmWeights 3 11 m (some (some j)) - projectedWeights 3 11 m (some (some j))) ∧
      componentBits z ≤ 241 := by
  rw [actual_correctionRatio 3 11 m j hj]
  exact actual_ratio12_component_bound hm j.property hj

end
end SPLP.RatioCertificate
