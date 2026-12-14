/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshSampleLaw
import SPLP.FiniteCoinLowerMarginal

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The whole driving lower-word list has the independent lower law,
for every list observable, including the entire lower trajectory. -/
theorem lower_word_list_law {n : ℕ} (b : ℝ) (depth : ℕ) (f : List (Fin n → Bool) → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws : List (BlockIndex n → Bool) =>
      f (ws.map (fun w i => blockWord w true i.castSucc))) =
      FiniteCoins.listExpectation b depth f :=
  FiniteCoins.listExpectation_map b (fun w i => w (true, i.castSucc))
    (FiniteCoins.expectation_secondLower b n) depth f

theorem lowerFirstBlocks_lower_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result n → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws => f ((runBlocks lowerFirstBlock F ws).dropLast)) =
      FiniteCoins.listExpectation b depth (fun ws => f (runTape F.dropLast ws)) :=
  (lowerFirstBlocks_projection_expectation b depth F f).trans
    (lower_word_list_law b depth (fun ws => f (runTape F.dropLast ws)))

theorem callExpectation_eq_phase {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    callExpectation b depth F f = phaseExpectation b F f := by
  have he : depth = 2 ^ n + (depth - 2 ^ n) := by omega
  rw [he, callExpectation_pad b (2 ^ n) (depth - 2 ^ n) F f le_rfl]
  rfl

/-- The original upper fresh-call sample, after deleting top pivots,
has exactly the original lower sample law. All starting rows are retained. -/
theorem sample_dropLast_law {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 2))) (f : Result (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => f ((sample (n + 1) F w).dropLast)) =
      FiniteCoins.expectation b (fun w => f (sample n F.dropLast w)) := by
  have hc : 2 ^ n ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
  calc
    _ = FiniteCoins.listExpectation b (2 ^ (n + 1))
        (fun ws => f ((runBlocks lowerFirstBlock F ws).dropLast)) :=
      (lowerFirstBlocks_sample_law b (2 ^ (n + 1)) F (fun out => f out.dropLast) le_rfl).symm
    _ = FiniteCoins.listExpectation b (2 ^ (n + 1)) (fun ws => f (runTape F.dropLast ws)) :=
      lowerFirstBlocks_lower_law b _ F f
    _ = phaseExpectation b F.dropLast f := callExpectation_eq_phase b _ F.dropLast f hc
    _ = _ := (sample_expectation b F.dropLast f).symm

end
end SPLP.Window.Fresh
