/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingFreshAccuracy

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- The printed cubic lower tail applies to either objective accuracy
or the exact-minimizer oracle-gap tolerance on the actual matching input. -/
theorem fresh_accuracy_cubic_lower_tail {c : ℝ} (hc : 10 ≤ c)
    {b ε : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    {q : ℕ} (hq : 3 ≤ q) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      ∃ t : ℕ, FreshAccuracyCount c q ε (exactMinimizerTolerance (q + 1)) w t ∧
        (t : ℝ) < (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4) ≤
      Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16) := by
  have hη := exactMinimizerTolerance_bounds hc (Nat.succ_pos q)
  rw [fresh_accuracy_lower_tail_eq hc q b _ hε hε1 hη.1 hη.2]
  exact fresh_cubic_lower_tail hb hb1 hq

/-- Literal fixed-b, all sufficiently large dimensions version of the
unnumbered accuracy-transfer sentence following thm:cubiccoins. -/
theorem fresh_accuracy_cubic_asymptotic {c : ℝ} (hc : 10 ≤ c)
    {b ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
        ∃ t : ℕ, FreshAccuracyCount c q ε (exactMinimizerTolerance (q + 1)) w t ∧
          (t : ℝ) < A * ((q : ℝ) + 1) ^ 3) ≤ Real.exp (-(D * ((q : ℝ) + 1) ^ 2)) := by
  obtain ⟨A, D, hA, hD, q₀, hq₀⟩ := fresh_cubic_asymptotic hb hb1
  refine ⟨A, D, hA, hD, q₀, ?_⟩
  intro q hq
  have hη := exactMinimizerTolerance_bounds hc (Nat.succ_pos q)
  rw [fresh_accuracy_lower_tail_eq hc q b _ hε hε1 hη.1 hη.2]
  exact hq₀ q hq

end
end SPLP.MatchingWindow
