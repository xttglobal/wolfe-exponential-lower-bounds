/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowOriginalLayerComparison
import SPLP.FiniteCoinMonotone

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Increasing payoffs of the actual G-B satisfy the same conditional
comparison. This is the finite-sum interface used for layer composition. -/
theorem original_layer_record_expectation {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (ps : List (Fin (n + 1)))
    (Q : TracedResult (n + 1) → Bool → Prop)
    (hrecord : ∀ lower B, Q lower B → lower.result.pivots = ps)
    (f : ℕ → ℝ) (hf : Monotone f) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
      Q (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w)) *
      FiniteCoins.expectation (b ^ 2) (fun v : Fin (firstCount ps) → Bool => f (FiniteCoins.wordCount v)) ≤
      FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
        if Q (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w)
          then f (sampleTopAfterInitial F w) else 0) := by
  apply FiniteCoins.event_expectation_ge_of_lower_tails b (b ^ 2) _ _ _ ?_ f hf
  intro t
  simpa only [Nat.cast_lt] using original_layer_record_comparison hb hb1 F hF ps Q hrecord (t : ℝ)

end
end SPLP.Window.Fresh
