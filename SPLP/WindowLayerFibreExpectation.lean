/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLayerStatistics
import SPLP.FiniteCoinIndependentObservation

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem original_layer_fibre_expectation {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (f : ℕ × ℕ → ℝ) (hf : Monotone f)
    (ps : List (Fin (n + 1))) (B : Bool) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool => lowerRecord F w = ps ∧ sampleInitialCoin (n + 1) w = B) *
      layerRecordPayoff b f ps B ≤
      FiniteCoins.eventExpectation b (fun w : CoinIndex (n + 1) → Bool =>
        lowerRecord F w = ps ∧ sampleInitialCoin (n + 1) w = B)
        (fun w => f (phaseStatistics (sample (n + 1) F w))) := by
  let g := fun c : ℕ => f (ps.length + 1 + B.toNat + c, firstCount ps + B.toNat)
  have hg : Monotone g := by
    intro a c hac
    exact hf ⟨by omega, le_rfl⟩
  have hh := original_layer_record_expectation hb hb1 F hF ps
    (fun lower coin => lower.result.pivots = ps ∧ coin = B) (fun _ _ ho => ho.1) g hg
  change _ ≤ FiniteCoins.eventExpectation b
    (fun w : CoinIndex (n + 1) → Bool => lowerRecord F w = ps ∧ sampleInitialCoin (n + 1) w = B)
    (fun w => g (sampleTopAfterInitial F w)) at hh
  have he := FiniteCoins.eventExpectation_congr_on b
    (fun w : CoinIndex (n + 1) → Bool => lowerRecord F w = ps ∧ sampleInitialCoin (n + 1) w = B)
    (fun w => g (sampleTopAfterInitial F w)) (fun w => f (phaseStatistics (sample (n + 1) F w)))
    (fun w hw => by rw [sample_statistics_layer F hF w, hw.1, hw.2])
  rw [he] at hh
  exact hh

/-- Sum every conditioning fibre, then integrate the actual independent
first coin. This yields the global two-statistic transition inequality. -/
theorem original_layer_transition_expectation {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (f : ℕ × ℕ → ℝ) (hf : Monotone f) :
    FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
      GraphComparison.layerExpectation b f ((lowerRecord F w).length + 1, firstCount (lowerRecord F w))) ≤
      FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
        f (phaseStatistics (sample (n + 1) F w))) := by
  have hind (ps : List (Fin (n + 1))) :
      FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool => lowerRecord F w = ps ∧ sampleInitialCoin (n + 1) w = true) =
        b * FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool => lowerRecord F w = ps) :=
    original_initialCoin_independent b F hF (fun lower => lower.result.pivots = ps)
  have hi := FiniteCoins.independent_observation_expectation b (lowerRecord F)
    (sampleInitialCoin (n + 1)) hind (layerRecordPayoff b f)
  simp only [layerRecordPayoff_mix] at hi
  rw [← hi]
  apply FiniteCoins.expectation_ge_of_fibre_bounds b
    (fun w : CoinIndex (n + 1) → Bool => (lowerRecord F w, sampleInitialCoin (n + 1) w))
    (fun obs => layerRecordPayoff b f obs.1 obs.2)
  intro obs
  rcases obs with ⟨ps, B⟩
  simpa only [Prod.mk.injEq] using original_layer_fibre_expectation hb hb1 F hF f hf ps B

end
end SPLP.Window.Fresh
