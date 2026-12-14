/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLayerMonotone
import SPLP.WindowGraphExpectation

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def phaseStatistics {n : ℕ} (out : Result n) : ℕ × ℕ :=
  (out.pivots.length + 1, firstCount out.pivots)

def lowerRecord {n : ℕ} (F : Rows (Fin (n + 2))) (w : CoinIndex (n + 1) → Bool) : List (Fin (n + 1)) :=
  (tracedSample (n + 1) F w).dropLast.result.pivots

theorem pivot_length_split {n : ℕ} (ps : List (Fin (n + 1))) :
    ps.length = (ps.filterMap (Fin.lastCases none some)).length + ps.count (Fin.last n) := by
  induction ps with
  | nil => simp
  | cons ν ps ih =>
    refine Fin.lastCases ?_ (fun μ => ?_) ν
    · simp [ih]
      omega
    · simp [ih]
      omega

theorem lowerRecord_eq {n : ℕ} (F : Rows (Fin (n + 2))) (w : CoinIndex (n + 1) → Bool) :
    lowerRecord F w = (sample (n + 1) F w).pivots.filterMap (Fin.lastCases none some) := by
  simp only [lowerRecord, TracedResult.dropLast, tracedSample_result, Result.dropLast]

/-- Exact count decomposition for the literal original process. -/
theorem sample_statistics_layer {n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : CoinIndex (n + 1) → Bool) :
    phaseStatistics (sample (n + 1) F w) =
      ((lowerRecord F w).length + 1 + (sampleInitialCoin (n + 1) w).toNat + sampleTopAfterInitial F w,
       firstCount (lowerRecord F w) + (sampleInitialCoin (n + 1) w).toNat) := by
  have hl := pivot_length_split (sample (n + 1) F w).pivots
  rw [← lowerRecord_eq] at hl
  have hb := sample_initial_le_top_count F hF w
  have hj := original_firstCount_recursion F hF w
  change firstCount (sample (n + 1) F w).pivots = firstCount (lowerRecord F w) + _ at hj
  have hB : (sampleInitialCoin (n + 1) w).toNat =
      (if sampleInitialCoin (n + 1) w = true then 1 else 0) := by
    cases sampleInitialCoin (n + 1) w <;> rfl
  apply Prod.ext
  · change (sample (n + 1) F w).pivots.length + 1 = _
    unfold sampleTopAfterInitial
    rw [hl, hB]
    omega
  · change firstCount (sample (n + 1) F w).pivots = _
    rw [hB]
    exact hj

def layerRecordPayoff (b : ℝ) (f : ℕ × ℕ → ℝ) {n : ℕ} (ps : List (Fin n)) (B : Bool) : ℝ :=
  FiniteCoins.binomialExpectation (b ^ 2) (firstCount ps)
    (fun c => f (ps.length + 1 + B.toNat + c, firstCount ps + B.toNat))

theorem layerRecordPayoff_mix (b : ℝ) (f : ℕ × ℕ → ℝ) {n : ℕ} (ps : List (Fin n)) :
    (1 - b) * layerRecordPayoff b f ps false + b * layerRecordPayoff b f ps true =
      GraphComparison.layerExpectation b f (ps.length + 1, firstCount ps) := by
  simp only [layerRecordPayoff, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
    GraphComparison.layerExpectation]

end
end SPLP.Window.Fresh
