/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockContinuation

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem runBlocks_continuation {n : ℕ} (b : ℝ)
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (h : ∀ F f, FiniteCoins.expectation b (fun w => continuationValue b f (blockOutcome (kernel F w))) =
      phaseExpectation b F f)
    (depth : ℕ) (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws => continuationValue b f (runBlocks kernel F ws)) =
      phaseExpectation b F f := by
  induction depth generalizing F f with
  | zero => simp [FiniteCoins.listExpectation, runBlocks, continuationValue, Result.join]
  | succ depth ih =>
    calc
      _ = FiniteCoins.expectation b (fun w => continuationValue b f (blockOutcome (kernel F w))) := by
        simp only [FiniteCoins.listExpectation, runBlocks, continuationValue_join]
        apply congrArg (FiniteCoins.expectation b)
        funext w
        exact ih (blockOutcome (kernel F w)).terminal (fun tail => f ((blockOutcome (kernel F w)).join tail))
      _ = _ := h F f

/-- The independently sampled lower-first blocks have exactly the law
of fresh individual calls once the proved block cap is reached. -/
theorem lowerFirstBlocks_call_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runBlocks lowerFirstBlock F ws)) =
      phaseExpectation b F f := by
  calc
    _ = FiniteCoins.listExpectation b depth (fun ws => continuationValue b f (runBlocks lowerFirstBlock F ws)) := by
      apply FiniteCoins.listExpectation_congr
      intro ws hw
      exact (continuationValue_finished b f _ (lowerFirstBlocks_finished F ws (by omega))).symm
    _ = _ := runBlocks_continuation b lowerFirstBlock (lowerFirstBlock_continuation b) depth F f

theorem serialBlocks_call_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runBlocks serialBlock F ws)) =
      phaseExpectation b F f :=
  (fresh_runBlocks_expectation b depth F f).symm.trans (lowerFirstBlocks_call_law b depth F f hcap)

end
end SPLP.Window.Fresh
