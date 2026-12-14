/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioLeaves8
import SPLP.CounterRatioIndicator

/- Generated symbolic sum bridges and exhaustive prefix/index cover.
   No counter-state enumeration or additional assumptions. -/
namespace SPLP.RatioCertificate
open Counter
noncomputable section

namespace K8Q1R3L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 3 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 3 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 2 1 = (a w : ℝ)/10 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 2 2 = (b w : ℝ)/10^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 4 8 1 = (t w : ℝ)/6553300822220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 4 8 2 = (u w : ℝ)/6553300822220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 3 = 28 := by norm_num [width]
  have hid : intervalRatio 8 1 3 w = splitCorrectionRatio 4 16 28 ((a w : ℝ)/10) ((b w : ℝ)/10^2) ((t w : ℝ)/6553300822220) ((u w : ℝ)/6553300822220^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R3L0

theorem interval_pair8_q1_r3 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 3 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 3 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R3L0.interval_component_bound w h

namespace K8Q1R4L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 4 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 4 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 3 1 = (a w : ℝ)/140 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 3 2 = (b w : ℝ)/140^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 5 8 1 = (t w : ℝ)/159836605420 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 5 8 2 = (u w : ℝ)/159836605420^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 4 = 82 := by norm_num [width]
  have hid : intervalRatio 8 1 4 w = splitCorrectionRatio 4 16 82 ((a w : ℝ)/140) ((b w : ℝ)/140^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R4L0

theorem interval_pair8_q1_r4 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 4 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 4 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R4L0.interval_component_bound w h

namespace K8Q1R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 5 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 4 1 = (a w : ℝ)/5740 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 4 2 = (b w : ℝ)/5740^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 8 1 = (t w : ℝ)/2620272220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 8 2 = (u w : ℝ)/2620272220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 8 1 5 w = splitCorrectionRatio 4 16 244 ((a w : ℝ)/5740) ((b w : ℝ)/5740^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R5L0

theorem interval_pair8_q1_r5 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 5 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R5L0.interval_component_bound w h

namespace K8Q1R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 6 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 5 1 = (a w : ℝ)/350140 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 5 2 = (b w : ℝ)/350140^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 8 1 = (t w : ℝ)/7178828 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 8 2 = (u w : ℝ)/7178828^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 8 1 6 w = splitCorrectionRatio 4 16 730 ((a w : ℝ)/350140) ((b w : ℝ)/350140^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R6L0

theorem interval_pair8_q1_r6 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 6 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R6L0.interval_component_bound w h

namespace K8Q1R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 6 1 = (a w : ℝ)/25560220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 6 2 = (b w : ℝ)/25560220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 1 7 w = splitCorrectionRatio 4 16 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R7L0

theorem interval_pair8_q1_r7 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 7 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R7L0.interval_component_bound w h

namespace K8Q1R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 1 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 2 = 1 := h.first
  have ha : intervalMoment w 2 7 1 = (a w : ℝ)/13981440340 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 2 7 2 = (b w : ℝ)/13981440340^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 1 = 4 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 1 = 16 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 1 8 w = splitCorrectionRatio 4 16 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q1R8L0

theorem interval_pair8_q1_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 1 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 1 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q1R8L0.interval_component_bound w h

namespace K8Q2R4L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 4 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 4 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 3 1 = (a w : ℝ)/28 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 3 2 = (b w : ℝ)/28^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 5 8 1 = (t w : ℝ)/159836605420 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 5 8 2 = (u w : ℝ)/159836605420^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 4 = 82 := by norm_num [width]
  have hid : intervalRatio 8 2 4 w = splitCorrectionRatio 14 116 82 ((a w : ℝ)/28) ((b w : ℝ)/28^2) ((t w : ℝ)/159836605420) ((u w : ℝ)/159836605420^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R4L0

theorem interval_pair8_q2_r4 (w : ℕ → ℤ) (h : IntervalCandidate 8 2 4 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 4 w ∧ componentBits z ≤ 105 := by
  exact K8Q2R4L0.interval_component_bound w h

namespace K8Q2R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 5 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 4 1 = (a w : ℝ)/1148 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 4 2 = (b w : ℝ)/1148^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 8 1 = (t w : ℝ)/2620272220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 8 2 = (u w : ℝ)/2620272220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 8 2 5 w = splitCorrectionRatio 14 116 244 ((a w : ℝ)/1148) ((b w : ℝ)/1148^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R5L0

theorem interval_pair8_q2_r5 (w : ℕ → ℤ) (h : IntervalCandidate 8 2 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 5 w ∧ componentBits z ≤ 105 := by
  exact K8Q2R5L0.interval_component_bound w h

namespace K8Q2R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 6 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 5 1 = (a w : ℝ)/70028 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 5 2 = (b w : ℝ)/70028^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 8 1 = (t w : ℝ)/7178828 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 8 2 = (u w : ℝ)/7178828^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 8 2 6 w = splitCorrectionRatio 14 116 730 ((a w : ℝ)/70028) ((b w : ℝ)/70028^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R6L0

theorem interval_pair8_q2_r6 (w : ℕ → ℤ) (h : IntervalCandidate 8 2 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 6 w ∧ componentBits z ≤ 105 := by
  exact K8Q2R6L0.interval_component_bound w h

namespace K8Q2R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 7 w)
    (hbit5 : w 5 = 0)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 6 1 = (a w : ℝ)/419020 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit5] <;> ring
  have hb : intervalMoment w 3 6 2 = (b w : ℝ)/419020^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit5] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit5] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit5] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 2 7 w = splitCorrectionRatio 14 116 2188 ((a w : ℝ)/419020) ((b w : ℝ)/419020^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R7L0

namespace K8Q2R7L1
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 7 w)
    (hbit5 : w 5 = 1)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 6 1 = (a w : ℝ)/25560220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst, hbit5] <;> ring
  have hb : intervalMoment w 3 6 2 = (b w : ℝ)/25560220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst, hbit5] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst, hbit5] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst, hbit5] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 2 7 w = splitCorrectionRatio 14 116 2188 ((a w : ℝ)/25560220) ((b w : ℝ)/25560220^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R7L1

theorem interval_pair8_q2_r7 (w : ℕ → ℤ) (h : IntervalCandidate 8 2 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 7 w ∧ componentBits z ≤ 105 := by
  rcases h.binary 5 with hbit5 | hbit5
  ·
    exact K8Q2R7L0.interval_component_bound w h hbit5
  ·
    exact K8Q2R7L1.interval_component_bound w h hbit5

namespace K8Q2R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 2 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 3 = 1 := h.first
  have ha : intervalMoment w 3 7 1 = (a w : ℝ)/13981440340 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 3 7 2 = (b w : ℝ)/13981440340^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 2 = 14 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 2 = 116 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 2 8 w = splitCorrectionRatio 14 116 6562 ((a w : ℝ)/13981440340) ((b w : ℝ)/13981440340^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q2R8L0

theorem interval_pair8_q2_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 2 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 2 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q2R8L0.interval_component_bound w h

namespace K8Q3R5L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 3 5 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 5 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 4 1 = (a w : ℝ)/82 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 4 2 = (b w : ℝ)/82^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 6 8 1 = (t w : ℝ)/2620272220 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 6 8 2 = (u w : ℝ)/2620272220^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 5 = 244 := by norm_num [width]
  have hid : intervalRatio 8 3 5 w = splitCorrectionRatio 42 900 244 ((a w : ℝ)/82) ((b w : ℝ)/82^2) ((t w : ℝ)/2620272220) ((u w : ℝ)/2620272220^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q3R5L0

theorem interval_pair8_q3_r5 (w : ℕ → ℤ) (h : IntervalCandidate 8 3 5 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 5 w ∧ componentBits z ≤ 105 := by
  exact K8Q3R5L0.interval_component_bound w h

namespace K8Q3R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 3 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 6 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 5 1 = (a w : ℝ)/10004 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 5 2 = (b w : ℝ)/10004^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 8 1 = (t w : ℝ)/7178828 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 8 2 = (u w : ℝ)/7178828^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 8 3 6 w = splitCorrectionRatio 42 900 730 ((a w : ℝ)/10004) ((b w : ℝ)/10004^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q3R6L0

theorem interval_pair8_q3_r6 (w : ℕ → ℤ) (h : IntervalCandidate 8 3 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 6 w ∧ componentBits z ≤ 105 := by
  exact K8Q3R6L0.interval_component_bound w h

namespace K8Q3R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 3 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 6 1 = (a w : ℝ)/3651460 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 6 2 = (b w : ℝ)/3651460^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 3 7 w = splitCorrectionRatio 42 900 2188 ((a w : ℝ)/3651460) ((b w : ℝ)/3651460^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q3R7L0

theorem interval_pair8_q3_r7 (w : ℕ → ℤ) (h : IntervalCandidate 8 3 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 7 w ∧ componentBits z ≤ 105 := by
  exact K8Q3R7L0.interval_component_bound w h

namespace K8Q3R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 3 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 4 = 1 := h.first
  have ha : intervalMoment w 4 7 1 = (a w : ℝ)/1997348620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 4 7 2 = (b w : ℝ)/1997348620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 3 = 42 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 3 = 900 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 3 8 w = splitCorrectionRatio 42 900 6562 ((a w : ℝ)/1997348620) ((b w : ℝ)/1997348620^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q3R8L0

theorem interval_pair8_q3_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 3 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 3 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q3R8L0.interval_component_bound w h

namespace K8Q4R6L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 4 6 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 6 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 5 1 = (a w : ℝ)/244 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 5 2 = (b w : ℝ)/244^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 7 8 1 = (t w : ℝ)/7178828 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 7 8 2 = (u w : ℝ)/7178828^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 6 = 730 := by norm_num [width]
  have hid : intervalRatio 8 4 6 w = splitCorrectionRatio 124 7624 730 ((a w : ℝ)/244) ((b w : ℝ)/244^2) ((t w : ℝ)/7178828) ((u w : ℝ)/7178828^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q4R6L0

theorem interval_pair8_q4_r6 (w : ℕ → ℤ) (h : IntervalCandidate 8 4 6 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 6 w ∧ componentBits z ≤ 105 := by
  exact K8Q4R6L0.interval_component_bound w h

namespace K8Q4R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 4 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 6 1 = (a w : ℝ)/89060 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 6 2 = (b w : ℝ)/89060^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 4 7 w = splitCorrectionRatio 124 7624 2188 ((a w : ℝ)/89060) ((b w : ℝ)/89060^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q4R7L0

theorem interval_pair8_q4_r7 (w : ℕ → ℤ) (h : IntervalCandidate 8 4 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 7 w ∧ componentBits z ≤ 105 := by
  exact K8Q4R7L0.interval_component_bound w h

namespace K8Q4R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 4 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 5 = 1 := h.first
  have ha : intervalMoment w 5 7 1 = (a w : ℝ)/48715820 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 5 7 2 = (b w : ℝ)/48715820^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 4 = 124 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 4 = 7624 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 4 8 w = splitCorrectionRatio 124 7624 6562 ((a w : ℝ)/48715820) ((b w : ℝ)/48715820^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q4R8L0

theorem interval_pair8_q4_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 4 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 4 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q4R8L0.interval_component_bound w h

namespace K8Q5R7L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 5 7 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 5 7 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 6 1 = (a w : ℝ)/730 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 6 2 = (b w : ℝ)/730^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 8 8 1 = (t w : ℝ)/6562 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 8 8 2 = (u w : ℝ)/6562^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 7 = 2188 := by norm_num [width]
  have hid : intervalRatio 8 5 7 w = splitCorrectionRatio 368 67160 2188 ((a w : ℝ)/730) ((b w : ℝ)/730^2) ((t w : ℝ)/6562) ((u w : ℝ)/6562^2) := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q5R7L0

theorem interval_pair8_q5_r7 (w : ℕ → ℤ) (h : IntervalCandidate 8 5 7 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 5 7 w ∧ componentBits z ≤ 105 := by
  exact K8Q5R7L0.interval_component_bound w h

namespace K8Q5R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 5 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 5 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 6 = 1 := h.first
  have ha : intervalMoment w 6 7 1 = (a w : ℝ)/798620 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 6 7 2 = (b w : ℝ)/798620^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 5 = 368 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 5 = 67160 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 5 8 w = splitCorrectionRatio 368 67160 6562 ((a w : ℝ)/798620) ((b w : ℝ)/798620^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q5R8L0

theorem interval_pair8_q5_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 5 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 5 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q5R8L0.interval_component_bound w h

namespace K8Q6R8L0
theorem interval_component_bound (w : ℕ → ℤ) (h : IntervalCandidate 8 6 8 w)
    : ∃ z : ℚ, (z : ℝ) = intervalRatio 8 6 8 w ∧ componentBits z ≤ 105 := by
  have hfirst : w 7 = 1 := h.first
  have ha : intervalMoment w 7 7 1 = (a w : ℝ)/2188 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, a, hfirst] <;> ring
  have hb : intervalMoment w 7 7 2 = (b w : ℝ)/2188^2 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, b, hfirst] <;> ring
  have ht : intervalMoment w 9 8 1 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, t, hfirst] <;> ring
  have hu : intervalMoment w 9 8 2 = 0 := by
    norm_num [intervalMoment, width, Finset.sum_Icc_succ_top, u, hfirst] <;> ring
  have hD : prefixWidth 3 6 = 1098 := by
    norm_num [prefixWidth, width, Finset.sum_range_succ]
  have hQ : prefixWidthSq 3 6 = 600060 := by
    norm_num [prefixWidthSq, width, Finset.sum_range_succ]
  have hd : width 3 8 = 6562 := by norm_num [width]
  have hid : intervalRatio 8 6 8 w = splitCorrectionRatio 1098 600060 6562 ((a w : ℝ)/2188) ((b w : ℝ)/2188^2) 0 0 := by
    unfold intervalRatio
    rw [ha, hb, ht, hu, hD, hQ, hd]
  rw [hid]
  apply component_bound w h.binary
  · simpa only [ha, ht, hD, hQ, add_zero] using h.linear_pos
  · simpa only [hb, hQ] using h.square_pos
  · simpa only [hid] using h.ratio_nonneg
  · simpa only [hid] using h.ratio_le_one
end K8Q6R8L0

theorem interval_pair8_q6_r8 (w : ℕ → ℤ) (h : IntervalCandidate 8 6 8 w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 6 8 w ∧ componentBits z ≤ 105 := by
  exact K8Q6R8L0.interval_component_bound w h

theorem interval_cover8 (q r : ℕ) (w : ℕ → ℤ) (h : IntervalCandidate 8 q r w) :
    ∃ z : ℚ, (z : ℝ) = intervalRatio 8 q r w ∧ componentBits z ≤ 105 := by
  have hq := h.prefix_pos
  have hqr := h.after_prefix
  have hr := h.index_le
  have hqmax : q ≤ 6 := by omega
  interval_cases q
  · interval_cases r
    · exact interval_pair8_q1_r3 w h
    · exact interval_pair8_q1_r4 w h
    · exact interval_pair8_q1_r5 w h
    · exact interval_pair8_q1_r6 w h
    · exact interval_pair8_q1_r7 w h
    · exact interval_pair8_q1_r8 w h
  · interval_cases r
    · exact interval_pair8_q2_r4 w h
    · exact interval_pair8_q2_r5 w h
    · exact interval_pair8_q2_r6 w h
    · exact interval_pair8_q2_r7 w h
    · exact interval_pair8_q2_r8 w h
  · interval_cases r
    · exact interval_pair8_q3_r5 w h
    · exact interval_pair8_q3_r6 w h
    · exact interval_pair8_q3_r7 w h
    · exact interval_pair8_q3_r8 w h
  · interval_cases r
    · exact interval_pair8_q4_r6 w h
    · exact interval_pair8_q4_r7 w h
    · exact interval_pair8_q4_r8 w h
  · interval_cases r
    · exact interval_pair8_q5_r7 w h
    · exact interval_pair8_q5_r8 w h
  · interval_cases r
    · exact interval_pair8_q6_r8 w h

theorem actual_ratio8_component_bound {m : ℕ} (hm : m < 2^7)
    {r : Fin 8} (hr : r ∈ corralIndices 7 m) (hrB : r ∉ ones 7 m) :
    ∃ z : ℚ, (z : ℝ) = correctionRatio 3 7 m r ∧ componentBits z ≤ 105 := by
  rw [correctionRatio_interval hm hr hrB]
  exact interval_cover8 _ _ _ (actual_interval_candidate hm hr hrB)

theorem actual_warm_ratio8_component_bound {m : ℕ} (hm : m < 2^7)
    (j : {j : Fin 8 // j ∈ corralIndices 7 m}) (hj : j.val ∉ ones 7 m) :
    ∃ z : ℚ, (z : ℝ) = warmWeights 3 7 m (some (some j)) /
      (warmWeights 3 7 m (some (some j)) - projectedWeights 3 7 m (some (some j))) ∧
      componentBits z ≤ 105 := by
  rw [actual_correctionRatio 3 7 m j hj]
  exact actual_ratio8_component_bound hm j.property hj

end
end SPLP.RatioCertificate
