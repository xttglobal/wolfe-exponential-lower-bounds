/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTraceProjection
import SPLP.WindowFirstCountSample

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Compatibility with the existing complete-history interface. -/
theorem runCallTrace_history {n : ℕ} (F : Rows (Fin n)) (ws : List (Fin n → Bool)) :
    (runCallTrace F ws).history = (callHistory F ws).map (fun c => (c.rows, c.support)) := by
  induction ws generalizing F with
  | nil => rfl
  | cons τ ws ih =>
    by_cases he : fixedSupport F τ = ∅
    · simp [runCallTrace, traceCall, runTape, he, TracedResult.join, callHistory]
    · simp [runCallTrace, traceCall, runTape, he, TracedResult.join, callHistory, ih]

theorem flat_lowerTrace_projection {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) :
    (runTraceBlocks lowerTraceBlock F (blockWords w)).dropLast =
      runCallTrace F.dropLast (lowerDrivingTape w) := by
  rw [lowerTraceBlocks_dropLast, map_blockWords_lowerDrivingTape]

theorem flat_trace_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : TracedResult (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth + 1) :
    FiniteCoins.expectation b (fun w : BlockCoinIndex depth n → Bool =>
      f (runTraceBlocks lowerTraceBlock F (blockWords w))) =
      FiniteCoins.expectation b (fun w => f (tracedSample n F w)) :=
  (FiniteCoins.expectation_ofFn b (depth + 1) (fun ws => f (runTraceBlocks lowerTraceBlock F ws))).trans
    (lowerTraceBlocks_sample_law b (depth + 1) F f hcap)

/-- Joint events retain the complete lower trace and any upper-result
statistic, so later conditioning can be transported without discarding
the lower history. -/
theorem flat_trace_joint_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : TracedResult n → Result (n + 1) → ℝ)
    (hcap : 2 ^ n ≤ depth + 1) :
    FiniteCoins.expectation b (fun w : BlockCoinIndex depth n → Bool =>
      f (runCallTrace F.dropLast (lowerDrivingTape w))
        (runBlocks lowerFirstBlock F (blockWords w))) =
      FiniteCoins.expectation b (fun w => f (tracedSample n F w).dropLast (sample n F w)) := by
  have h := flat_trace_sample_law b depth F (fun out => f out.dropLast out.result) hcap
  simpa only [flat_lowerTrace_projection, lowerTraceBlocks_result, tracedSample_result] using h

end
end SPLP.Window.Fresh
