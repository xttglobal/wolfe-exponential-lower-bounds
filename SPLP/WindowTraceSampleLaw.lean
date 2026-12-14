/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTraceBlockLaw
import SPLP.WindowFreshSampleLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def runTraceBlocks {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → TracedResult (n + 1)) :
    Rows (Fin (n + 1)) → List (BlockIndex n → Bool) → TracedResult (n + 1)
  | F, [] => ⟨⟨F, [], false⟩, []⟩
  | F, w :: ws => (kernel F w).join (runTraceBlocks kernel (kernel F w).result.terminal ws)

theorem runTraceBlocks_result {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → TracedResult (n + 1))
    (view : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (h : ∀ F w, (kernel F w).result = blockOutcome (view F w))
    (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    (runTraceBlocks kernel F ws).result = runBlocks view F ws := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih => simp only [runTraceBlocks, TracedResult.join_result, ih, h, runBlocks]

theorem runTraceBlocks_continuation {n : ℕ} (b : ℝ)
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → TracedResult (n + 1))
    (h : ∀ F f, FiniteCoins.expectation b (fun w => traceContinuation b f (kernel F w)) =
      phaseTraceExpectation b F f)
    (depth : ℕ) (F : Rows (Fin (n + 1))) (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws => traceContinuation b f (runTraceBlocks kernel F ws)) =
      phaseTraceExpectation b F f := by
  induction depth generalizing F f with
  | zero => simp [FiniteCoins.listExpectation, runTraceBlocks, traceContinuation,
      TracedResult.join, Result.join]
  | succ depth ih =>
    calc
      _ = FiniteCoins.expectation b (fun w => traceContinuation b f (kernel F w)) := by
        simp only [FiniteCoins.listExpectation, runTraceBlocks, traceContinuation_join]
        apply congrArg (FiniteCoins.expectation b)
        funext w
        exact ih (kernel F w).result.terminal (fun tail => f ((kernel F w).join tail))
      _ = _ := h F f

theorem lowerTraceBlocks_result {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) :
    (runTraceBlocks lowerTraceBlock F ws).result = runBlocks lowerFirstBlock F ws :=
  runTraceBlocks_result lowerTraceBlock lowerFirstBlock lowerTraceBlock_result F ws

theorem lowerTraceBlocks_call_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : TracedResult (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runTraceBlocks lowerTraceBlock F ws)) =
      phaseTraceExpectation b F f := by
  calc
    _ = FiniteCoins.listExpectation b depth (fun ws =>
        traceContinuation b f (runTraceBlocks lowerTraceBlock F ws)) := by
      apply FiniteCoins.listExpectation_congr
      intro ws hw
      apply (traceContinuation_finished b f _ ?_).symm
      rw [lowerTraceBlocks_result]
      exact lowerFirstBlocks_finished F ws (by omega)
    _ = _ := runTraceBlocks_continuation b lowerTraceBlock (lowerTraceBlock_continuation b) depth F f

def tracedSample (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    TracedResult (n + 1) := runCallTrace F (coinTape n w)

theorem tracedSample_result {n : ℕ} (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    (tracedSample n F w).result = sample n F w := runCallTrace_result F (coinTape n w)

theorem tracedSample_expectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => f (tracedSample n F w)) = phaseTraceExpectation b F f :=
  FiniteCoins.expectation_ofFn b (2 ^ n) (fun ws => f (runCallTrace F ws))

/-- Joint law of the complete literal row/support history and the
original result. This includes arbitrary joint events, not only marginals. -/
theorem lowerTraceBlocks_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : TracedResult (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runTraceBlocks lowerTraceBlock F ws)) =
      FiniteCoins.expectation b (fun w => f (tracedSample n F w)) :=
  (lowerTraceBlocks_call_law b depth F f hcap).trans (tracedSample_expectation b F f).symm

theorem lowerTraceBlocks_sample_event {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (P : TracedResult (n + 1) → Prop) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws =>
      if P (runTraceBlocks lowerTraceBlock F ws) then 1 else 0) =
      FiniteCoins.expectation b (fun w => if P (tracedSample n F w) then 1 else 0) :=
  lowerTraceBlocks_sample_law b depth F (fun out => if P out then 1 else 0) hcap

end
end SPLP.Window.Fresh
