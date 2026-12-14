/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMarginLimit
import SPLP.StarMarginCounterexample

/-! The actual finite minimum, its five printed values, and its convergence.
The proof uses scalar bounds for arbitrary states, not a growing certificate. -/
namespace SPLP.Star
noncomputable section
open Counter Filter
open scoped Topology

theorem positiveStates_nonempty (b : ℕ) : (Finset.Icc 1 (2 ^ b)).Nonempty := by
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩⟩
  have : 0 < (2 : ℕ) ^ b := by positivity
  omega

def positiveMinimum (c : ℝ) (b : ℕ) : ℝ :=
  (Finset.Icc 1 (2 ^ b)).inf' (positiveStates_nonempty b) (margin c b)

theorem le_positiveMinimum {c x : ℝ} {b : ℕ}
    (h : ∀ m, 0 < m → m ≤ 2 ^ b → x ≤ margin c b m) : x ≤ positiveMinimum c b := by
  apply Finset.le_inf'
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  exact h m (by omega) hhi

theorem positiveMinimum_le {c : ℝ} {b m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ 2 ^ b) : positiveMinimum c b ≤ margin c b m := by
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨by omega, hm⟩)

theorem positiveMinimum_squeeze {c : ℝ} (hc : 3 ≤ c) {b : ℕ} (hb : 2 ≤ b) :
    min 3 (firstMargin c (b + 1)) ≤ positiveMinimum c b ∧
      positiveMinimum c b ≤ firstMargin c (b + 1) := by
  have hfirst := margin_first hc (by omega : 0 < b)
  constructor
  · apply le_positiveMinimum
    intro m hm0 hm
    by_cases h1 : m = 1
    · subst m; rw [hfirst]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (margin_after_first hc hb (by omega) hm)
  · rw [← hfirst]
    apply positiveMinimum_le (by decide)
    have : 0 < (2 : ℕ) ^ b := by positivity
    omega

theorem positiveMinimum_eq_first {c : ℝ} (hc : 3 ≤ c) {b : ℕ} (hb : 2 ≤ b)
    (hfirst : firstMargin c (b + 1) ≤ 3) :
    positiveMinimum c b = firstMargin c (b + 1) := by
  obtain ⟨hlo, hhi⟩ := positiveMinimum_squeeze hc hb
  rw [min_eq_right hfirst] at hlo
  exact le_antisymm hhi hlo

/-- Convergence of the actual minimum over all positive completed states,
including the terminal state, for every real c>=3. -/
theorem positiveMinimum_tendsto {c : ℝ} (hc : 3 ≤ c) :
    Tendsto (positiveMinimum c) atTop (𝓝 (2 * c / (c - 1))) := by
  have hlim := (firstMargin_tendsto (show 1 < c by linarith)).comp (tendsto_add_atTop_nat 1)
  have hle : 2 * c / (c - 1) ≤ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < c - 1)]; linarith
  have hlow : Tendsto (fun b => min 3 (firstMargin c (b + 1)))
      atTop (𝓝 (2 * c / (c - 1))) := by
    simpa only [min_eq_right hle, Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3)).min hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlim
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with b hb
    exact (positiveMinimum_squeeze hc hb).1
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with b hb
    exact (positiveMinimum_squeeze hc hb).2

theorem positiveMinimum_dimension_two : positiveMinimum 3 1 = 9 / 4 := by
  apply le_antisymm
  · have h := positiveMinimum_le (c := 3) (b := 1) (m := 2) (by norm_num) (by norm_num)
    have ht : margin 3 1 2 = 9 / 4 := by
      have h := margin_terminal (by norm_num : (3 : ℝ) ≤ 3) 1
      norm_num at h ⊢
      exact h
    rwa [ht] at h
  · apply le_positiveMinimum
    intro m hm0 hm
    norm_num at hm
    interval_cases m
    · rw [margin_first (by norm_num : (3 : ℝ) ≤ 3) (by norm_num : 0 < 1)]
      norm_num [firstMargin, prefixWidth, prefixWidthSq, width, Finset.sum_range_succ]
    · have h := margin_terminal (by norm_num : (3 : ℝ) ≤ 3) 1
      norm_num at h
      rw [h]

/-- All five rational entries in the table, in manuscript dimensions
r=2,...,6 (the counter parameter b equals r-1). -/
theorem positiveMinimum_table :
    positiveMinimum 3 1 = 9 / 4 ∧
    positiveMinimum 3 2 = 208 / 75 ∧
    positiveMinimum 3 3 = 5595 / 1906 ∧
    positiveMinimum 3 4 = 1089 / 365 ∧
    positiveMinimum 3 5 = 299663 / 100010 := by
  refine ⟨positiveMinimum_dimension_two, ?_, ?_, ?_, ?_⟩ <;>
    rw [positiveMinimum_eq_first (by norm_num : (3 : ℝ) ≤ 3) (by norm_num)
      (by norm_num [firstMargin, prefixWidth, prefixWidthSq, width, Finset.sum_range_succ])] <;>
    norm_num [firstMargin, prefixWidth, prefixWidthSq, width, Finset.sum_range_succ]

theorem positiveMinimum_counterexample :
    positiveMinimum 3 8 = 54489617 / 18162796 ∧
    positiveMinimum 3 9 = 840614709 / 280200686 ∧
    3 < positiveMinimum 3 9 ∧ positiveMinimum 3 9 < positiveMinimum 3 8 := by
  have h8 : positiveMinimum 3 8 = 54489617 / 18162796 := by
    apply le_antisymm
    · have h := positiveMinimum_le (c := 3) (b := 8) (m := 1) (by norm_num) (by norm_num)
      rwa [margin_8_1] at h
    · exact le_positiveMinimum positive_margin_minimum_8.1
  have h9 : positiveMinimum 3 9 = 840614709 / 280200686 := by
    apply le_antisymm
    · have h := positiveMinimum_le (c := 3) (b := 9) (m := 1) (by norm_num) (by norm_num)
      rwa [margin_9_1] at h
    · exact le_positiveMinimum positive_margin_minimum_9.1
  exact ⟨h8, h9, by rw [h9]; norm_num, by rw [h8, h9]; norm_num⟩

/-- All general-parameter assertions of the corrected margin remark. The
literal table and nonmonotonicity witnesses are proved immediately above. -/
theorem star_margin_remark {c : ℝ} (hc : 3 ≤ c) :
    (∀ b, margin c b 0 = 1 ∧ ∀ m ≤ 2 ^ b, 1 ≤ margin c b m) ∧
    Tendsto (positiveMinimum c) atTop (𝓝 (2 * c / (c - 1))) ∧
    Tendsto (positiveMinimum 3) atTop (𝓝 3) ∧
    Tendsto (positiveMinimum 4) atTop (𝓝 (8 / 3)) := by
  refine ⟨margin_global_minimum hc, positiveMinimum_tendsto hc, ?_, ?_⟩
  · convert! positiveMinimum_tendsto (by norm_num : (3 : ℝ) ≤ 3) using 1 <;> norm_num
  · convert! positiveMinimum_tendsto (by norm_num : (3 : ℝ) ≤ 4) using 1 <;> norm_num

end
end SPLP.Star
