/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstCountProjection
import SPLP.WindowInitialCoin

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Exact layer recursion on every nonempty block list. Top updates
after the first effective call cannot contribute a second first coin. -/
theorem lowerFirstBlocks_firstCount {n : ℕ} (F : Rows (Fin (n + 2)))
    (w : BlockIndex (n + 1) → Bool) (ws : List (BlockIndex (n + 1) → Bool)) :
    firstCount (runBlocks lowerFirstBlock F (w :: ws)).pivots =
      firstCount (runTape F.dropLast ((w :: ws).map (fun v i => blockWord v true i.castSucc))).pivots +
      (if TopSelected F w then 1 else 0) := by
  calc
    _ = firstCount ((runBlocks lowerFirstBlock F (w :: ws)).dropLast).pivots +
        (if TopSelected F w then 1 else 0) := by
      rw [firstCount_split, firstCountsAt_top_lowerFirstBlocks]
      simp only [decide_eq_true_eq, Result.dropLast]
    _ = _ := by rw [lowerFirstBlocks_dropLast]

/-- For an e_0 entry, the extra first-effective count is precisely the
first top Bernoulli coin whose lower-tape independence is proved above. -/
theorem lowerFirstBlocks_firstCount_natural {n : ℕ} (F : Rows (Fin (n + 2)))
    (hF : NaturalGamma F) (w : BlockIndex (n + 1) → Bool) (ws : List (BlockIndex (n + 1) → Bool)) :
    firstCount (runBlocks lowerFirstBlock F (w :: ws)).pivots =
      firstCount (runTape F.dropLast ((w :: ws).map (fun v i => blockWord v true i.castSucc))).pivots +
      (if w (false, Fin.last (n + 1)) = true then 1 else 0) := by
  by_cases ht : w (false, Fin.last (n + 1)) = true <;>
    simpa [topSelected_natural F hF, ht] using lowerFirstBlocks_firstCount F w ws

/-- Literal-coin fidelity also applies to the flattened lower-first
execution, so the layer statistic is the manuscript's first-coin count. -/
theorem lowerFirstBlocks_firstCount_coins {n : ℕ} (F : Rows (Fin (n + 1)))
    (hF : NaturalGamma F) (ws : List (BlockIndex n → Bool)) :
    firstCount (runBlocks lowerFirstBlock F ws).pivots =
      ∑ r : Fin (n + 1), if r.val ≠ 0 ∧
        firstEffectiveCoin r F (flattenBlocks lowerFirstBlock (fun G w => blockTape G (reorderBlock G w)) F ws) = some true
        then 1 else 0 := by
  rw [lowerFirstBlocks_execution]
  exact firstCount_natural F hF _

/-- The original fresh-call sample has the same law for first-effective
counts as the independent lower-first construction. -/
theorem firstCount_sample_law {n : ℕ} (b : ℝ) (depth : ℕ) (F : Rows (Fin (n + 1)))
    (f : ℕ → ℝ) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws => f (firstCount (runBlocks lowerFirstBlock F ws).pivots)) =
      FiniteCoins.expectation b (fun w => f (firstCount (sample n F w).pivots)) :=
  lowerFirstBlocks_sample_law b depth F (fun out => f (firstCount out.pivots)) hcap

end
end SPLP.Window.Fresh
