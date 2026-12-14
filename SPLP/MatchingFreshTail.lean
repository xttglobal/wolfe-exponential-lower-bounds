/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingFreshRun
import SPLP.WindowGraphBundleTail

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical
open Window.GraphComparison

/-- Stochastic comparison with the explicit aggregate graph at every
real threshold. The underlying matching cost is the checked literal run. -/
theorem fresh_graph_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (q : ℕ) (t : ℝ) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < t) ≤
    FiniteCoins.expectation b (fun B : Sources q 0 → Bool =>
      FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool =>
        ((1 + bundleLength q 0 B C : ℕ) : ℝ) < t)) := by
  let f : ℕ → ℝ := fun x => if (x : ℝ) < t then 1 else 0
  have hf : Monotone (fun x => -f x) := by
    intro x y hxy
    exact negative_lower_indicator_monotone t (show (x, 0) ≤ (y, 0) from ⟨hxy, le_rfl⟩)
  have hh := fresh_graph_expectation hb hb1 q (fun x => -f x) hf
  rw [← bundleExpectation_eq] at hh
  unfold bundleExpectation at hh
  simp only [FiniteCoins.expectation_neg] at hh
  have hl := neg_le_neg_iff.mp hh
  simpa only [f, FiniteCoins.mass_eq_expectation_indicator] using hl

/-- The printed two-term tail. Here q=k-1, so q>=3 is the printed k>=4. -/
theorem fresh_cubic_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {q : ℕ} (hq : 3 ≤ q) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4) ≤
      Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16) :=
  (fresh_graph_lower_tail hb hb1 q _).trans (bundle_lower_tail hb hb1 hq)

end
end SPLP.MatchingWindow
