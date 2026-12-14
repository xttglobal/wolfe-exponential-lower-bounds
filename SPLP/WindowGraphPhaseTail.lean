/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowIndependentGraphLaw

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

theorem explicitGraphExpectation_neg (b : ℝ) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    explicitGraphExpectation b n (fun s => -f s) = -explicitGraphExpectation b n f := by
  unfold explicitGraphExpectation
  simp only [FiniteCoins.expectation_neg]

theorem negative_lower_indicator_monotone (t : ℝ) :
    Monotone (fun s : ℕ × ℕ => -(if (s.1 : ℝ) < t then 1 else 0 : ℝ)) := by
  intro s u hsu
  have hsule : (s.1 : ℝ) ≤ u.1 := Nat.cast_le.mpr hsu.1
  by_cases hs : (s.1 : ℝ) < t
  · by_cases hu : (u.1 : ℝ) < t <;> simp [hs, hu]
  · have hu : ¬(u.1 : ℝ) < t := fun h => hs (lt_of_le_of_lt hsule h)
    simp [hs, hu]

/-- The printed phase stochastic domination, at every real threshold,
against independent sources and every ordered-pair edge of parameter b^2. -/
theorem phase_graph_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (F : Rows (Fin (n + 1))) (hF : NaturalGamma F) (t : ℝ) :
    FiniteCoins.mass b (fun w : Fresh.CoinIndex n → Bool => (Fresh.duration n F w : ℝ) < t) ≤
      FiniteCoins.expectation b (fun sources : Fin n → Bool =>
        FiniteCoins.mass (b ^ 2) (fun edges : Edge n → Bool =>
          ((graphStatistics sources edges).1 : ℝ) < t)) := by
  let f : ℕ × ℕ → ℝ := fun s => if (s.1 : ℝ) < t then 1 else 0
  have ha : FiniteCoins.expectation b (fun w => f (Fresh.phaseStatistics (Fresh.sample n F w))) =
      FiniteCoins.mass b (fun w : Fresh.CoinIndex n → Bool => (Fresh.duration n F w : ℝ) < t) := by
    rw [FiniteCoins.mass_eq_expectation_indicator]
    apply congrArg (FiniteCoins.expectation b)
    funext w
    by_cases hw : (Fresh.duration n F w : ℝ) < t
    · dsimp only [Fresh.duration] at hw
      simp [f, Fresh.phaseStatistics, Fresh.duration, hw]
    · dsimp only [Fresh.duration] at hw
      simp [f, Fresh.phaseStatistics, Fresh.duration, hw]
  have hg : explicitGraphExpectation b n f =
      FiniteCoins.expectation b (fun sources : Fin n → Bool =>
        FiniteCoins.mass (b ^ 2) (fun edges : Edge n → Bool => ((graphStatistics sources edges).1 : ℝ) < t)) := by
    unfold explicitGraphExpectation
    apply congrArg (FiniteCoins.expectation b)
    funext sources
    rw [FiniteCoins.mass_eq_expectation_indicator]
  have hh := phase_explicitGraph_expectation hb hb1 n F hF
    (fun s => -f s) (negative_lower_indicator_monotone t)
  rw [explicitGraphExpectation_neg, FiniteCoins.expectation_neg] at hh
  have hl := neg_le_neg_iff.mp hh
  rwa [ha, hg] at hl

end
end SPLP.Window.GraphComparison
