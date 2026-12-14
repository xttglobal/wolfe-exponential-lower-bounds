/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockCallLaw
import SPLP.FiniteCoinTapeLaw
import SPLP.WindowFinitePhase

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem sample_expectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => f (sample n F w)) = phaseExpectation b F f :=
  FiniteCoins.expectation_ofFn b (2 ^ n) (fun ws => f (runTape F ws))

/-- Equality with the original flat fresh-call sample, for every
observable of terminal rows, the complete pivot list and the stop flag. -/
theorem lowerFirstBlocks_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runBlocks lowerFirstBlock F ws)) =
      FiniteCoins.expectation b (fun w => f (sample n F w)) :=
  (lowerFirstBlocks_call_law b depth F f hcap).trans (sample_expectation b F f).symm

theorem serialBlocks_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (runBlocks serialBlock F ws)) =
      FiniteCoins.expectation b (fun w => f (sample n F w)) :=
  (serialBlocks_call_law b depth F f hcap).trans (sample_expectation b F f).symm

theorem lowerFirstBlocks_sample_event {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (P : Result (n + 1) → Prop) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => if P (runBlocks lowerFirstBlock F ws) then 1 else 0) =
      FiniteCoins.expectation b (fun w => if P (sample n F w) then 1 else 0) :=
  lowerFirstBlocks_sample_law b depth F (fun out => if P out then 1 else 0) hcap

theorem lowerFirstBlocks_duration_expectation {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => ((runBlocks lowerFirstBlock F ws).pivots.length + 1 : ℕ)) =
      FiniteCoins.expectation b (fun w => (duration n F w : ℝ)) :=
  lowerFirstBlocks_sample_law b depth F (fun out => (out.pivots.length + 1 : ℕ)) hcap

end
end SPLP.Window.Fresh
