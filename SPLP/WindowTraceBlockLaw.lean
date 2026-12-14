/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTraceContinuation

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def serialTraceBlock {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    TracedResult (n + 1) := runCallTrace F (blockTape F w)

/-- Record the actual calls after the checked measure-preserving word
rearrangement. No history is reconstructed from terminal rows. -/
def lowerTraceBlock {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    TracedResult (n + 1) := serialTraceBlock F (reorderBlock F w)

theorem serialTraceBlock_result {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    (serialTraceBlock F w).result = blockOutcome (serialBlock F w) := by
  rw [serialTraceBlock, runCallTrace_result, serialBlock_execution]

theorem lowerTraceBlock_result {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    (lowerTraceBlock F w).result = blockOutcome (lowerFirstBlock F w) := by
  rw [lowerTraceBlock, serialTraceBlock_result, serialBlock_reorder]

theorem fresh_traceBlock_expectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => f (lowerTraceBlock F w)) =
      FiniteCoins.expectation b (fun w => f (serialTraceBlock F w)) :=
  FiniteCoins.expectation_equiv b (reorderBlockEquiv F) (reorderBlock_weight b F)
    (fun w => f (serialTraceBlock F w))

theorem serialTraceBlock_continuation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => traceContinuation b f (serialTraceBlock F w)) =
      phaseTraceExpectation b F f := by
  rw [FiniteCoins.expectation_pairWord]
  calc
    _ = FiniteCoins.expectation b (fun τ => traceContinuation b f (traceCall F τ)) := by
      apply congrArg (FiniteCoins.expectation b)
      funext τ
      by_cases ht : Fin.last n ∈ fixedSupport F τ
      · simp only [serialTraceBlock, blockTape, TopSelected, blockWord_pair_false,
          blockWord_pair_true, if_pos ht]
        calc
          _ = FiniteCoins.expectation b (fun υ => traceContinuation b f
              ((traceCall F τ).join (traceCall (traceCall F τ).result.terminal υ))) := by
            apply congrArg (FiniteCoins.expectation b)
            funext υ
            simp only [runCallTrace, TracedResult.join_empty]
          _ = _ := (traceContinuation_call b f (traceCall F τ)).symm
      · simp only [serialTraceBlock, blockTape, TopSelected, blockWord_pair_false,
          blockWord_pair_true, if_neg ht, runCallTrace_singleton, FiniteCoins.expectation_const]
    _ = _ := (phaseTraceExpectation_call b F f).symm

theorem lowerTraceBlock_continuation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => traceContinuation b f (lowerTraceBlock F w)) =
      phaseTraceExpectation b F f :=
  (fresh_traceBlock_expectation b F (traceContinuation b f)).trans
    (serialTraceBlock_continuation b F f)

end
end SPLP.Window.Fresh
