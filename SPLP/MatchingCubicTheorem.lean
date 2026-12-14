/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingFreshAsymptotic

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical
open Window.GraphComparison

/-- All clauses of the printed cubic theorem, with the literal fresh
matching oracle and arbitrary legal run choices made explicit.
The phase index n means N-1; the matching index q means k-1. -/
structure FreshCubicConclusion (b : ℝ) : Prop where
  phase_domination : ∀ (n : ℕ) (F : Window.Rows (Fin (n + 1))), Window.NaturalGamma F → ∀ t : ℝ,
    FiniteCoins.mass b (fun w : Window.Fresh.CoinIndex n → Bool => (Window.Fresh.duration n F w : ℝ) < t) ≤
      FiniteCoins.expectation b (fun B : Fin n → Bool =>
        FiniteCoins.mass (b ^ 2) (fun C : Edge n → Bool => ((graphStatistics B C).1 : ℝ) < t))
  pair_orientation : ∀ (q : ℕ) (w : Window.Fresh.AllRunCoinIndex q → Bool)
      (t : Fin (Window.Fresh.freshRunHorizon q + 1)) (j : Fin (q + 1)),
    orderWord (wordTie (q + 1) (Window.Fresh.freshSchedule q w t.val)) j.val = w (t, j)
  oracle_minimizes : ∀ (c : ℝ), 10 ≤ c → ∀ (q : ℕ) (w : Window.Fresh.AllRunCoinIndex q → Bool)
      (t : ℕ) (y : Space (q + 1)),
    freshOracle c q w t y ∈ basePolytope (setFunction c (q + 1)) ∧
      ∀ z ∈ basePolytope (setFunction c (q + 1)), inner ℝ (freshOracle c q w t y) y ≤ inner ℝ z y
  run_exists : ∀ (c : ℝ), 10 ≤ c → ∀ (q : ℕ) (w : Window.Fresh.AllRunCoinIndex q → Bool),
    Nonempty (WolfeScheduledRun (freshOracle c q w) (start c (q + 1)) (freshDuration q w))
  run_cost_unique : ∀ (c : ℝ), 10 ≤ c → ∀ (q : ℕ) (w : Window.Fresh.AllRunCoinIndex q → Bool)
      (N : ℕ), WolfeScheduledRun (freshOracle c q w) (start c (q + 1)) N → N = freshDuration q w
  order_run_cost_unique : ∀ (c : ℝ), 10 ≤ c → ∀ (q : ℕ) (w : Window.Fresh.AllRunCoinIndex q → Bool)
      (ties : ℕ → Fin (q + 1) ⊕ Fin (q + 1) → ℕ), (∀ t, Function.Injective (ties t)) →
      (∀ t (j : Fin (q + 1)), orderWord (ties t) j.val = Window.Fresh.freshSchedule q w t j.val) →
      ∀ N : ℕ, WolfeScheduledRun (fun t => orderOracle c (q + 1) (ties t)) (start c (q + 1)) N →
        N = freshDuration q w
  graph_domination : ∀ (q : ℕ) (t : ℝ),
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool => (freshDuration q w : ℝ) < t) ≤
      FiniteCoins.expectation b (fun B : Sources q 0 → Bool =>
        FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool => ((1 + bundleLength q 0 B C : ℕ) : ℝ) < t))
  mean_lower : ∀ q : ℕ,
    (q + 1 : ℕ) + b * (q.choose 2 : ℝ) + b ^ 3 * (q.choose 3 : ℝ) ≤
      FiniteCoins.expectation b (fun w : Window.Fresh.AllRunCoinIndex q → Bool => (freshDuration q w : ℝ))
  printed_tail : ∀ q : ℕ, 3 ≤ q →
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4) ≤
      Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16)
  fixed_bias : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < A * ((q : ℝ) + 1) ^ 3) ≤ Real.exp (-(D * ((q : ℝ) + 1) ^ 2))

/-- Theorem thm:cubiccoins, including its fixed-b asymptotic consequence.
The graph product law and degree identities are proved in the imported
modules; no law, tail, execution or independence certificate is assumed. -/
theorem cubiccoins {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : FreshCubicConclusion b where
  phase_domination n F hF t := phase_graph_lower_tail hb.le hb1.le n F hF t
  pair_orientation := fresh_pair_orientation
  oracle_minimizes c hc q w t y := freshOracle_minimizes (by linarith) q w t y
  run_exists c hc q w := fresh_execution hc q w
  run_cost_unique c hc q w N run := fresh_run_duration hc q w run
  order_run_cost_unique c hc q w ties ht hτ N run := fresh_order_run_duration hc q w ties ht hτ run
  graph_domination := fresh_graph_lower_tail hb.le hb1.le
  mean_lower := fresh_mean_lower hb.le hb1.le
  printed_tail q hq := fresh_cubic_lower_tail hb.le hb1.le hq
  fixed_bias := fresh_cubic_asymptotic hb hb1.le

end
end SPLP.MatchingWindow
