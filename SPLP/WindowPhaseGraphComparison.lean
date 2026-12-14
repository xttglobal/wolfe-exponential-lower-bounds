/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLayerFibreExpectation

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem phase_layer_expectation {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (f : ℕ × ℕ → ℝ) (hf : Monotone f) :
    FiniteCoins.expectation b (fun w : CoinIndex n → Bool =>
      GraphComparison.layerExpectation b f (phaseStatistics (sample n F.dropLast w))) ≤
      FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
        f (phaseStatistics (sample (n + 1) F w))) := by
  have hl := sample_lowerTrace_law b F
    (fun out => GraphComparison.layerExpectation b f (phaseStatistics out.result))
  simp only [tracedSample_result] at hl
  change FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
      GraphComparison.layerExpectation b f ((lowerRecord F w).length + 1, firstCount (lowerRecord F w))) = _ at hl
  rw [← hl]
  exact original_layer_transition_expectation hb hb1 F hF f hf

theorem sample_statistics_zero (F : Rows (Fin 1)) (w : CoinIndex 0 → Bool) :
    phaseStatistics (sample 0 F w) = (1, 0) := by
  have hd := (sample_phase 0 F w).singleton
  change (sample 0 F w).pivots.length + 1 = 1 at hd
  have hn : (sample 0 F w).pivots = [] := List.length_eq_zero_iff.mp (by omega)
  simp [phaseStatistics, hn, firstCount]

/-- Uniform phase comparison for every natural triangular entry, in
the two-statistic increasing-payoff order needed for subsequent layers. -/
theorem phase_graph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (F : Rows (Fin (n + 1))) (hF : NaturalGamma F)
    (f : ℕ × ℕ → ℝ) (hf : Monotone f) :
    GraphComparison.graphExpectation b n f ≤
      FiniteCoins.expectation b (fun w => f (phaseStatistics (sample n F w))) := by
  induction n generalizing f with
  | zero =>
    simp only [GraphComparison.graphExpectation, sample_statistics_zero, FiniteCoins.expectation_const]
    exact le_rfl
  | succ n ih =>
    exact (ih F.dropLast (naturalGamma_dropLast F hF) (GraphComparison.layerExpectation b f)
      (GraphComparison.layerExpectation_monotone hb hb1 f hf)).trans
      (phase_layer_expectation hb hb1 F hF f hf)

end
end SPLP.Window.Fresh
