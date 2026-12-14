/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockProjection
import SPLP.FiniteCoinLists

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Equality for the actually executed result, including all pivots and
terminal rows. Fresh candidate pairs are sampled by independent finite sums. -/
theorem fresh_runBlocks_expectation {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws => f (runBlocks lowerFirstBlock F ws)) =
      FiniteCoins.listExpectation b depth (fun ws => f (runBlocks serialBlock F ws)) := by
  induction depth generalizing F f with
  | zero => rfl
  | succ depth ih =>
    let next : BlockView n → ℝ := fun v => FiniteCoins.listExpectation b depth
      (fun ws => f ((blockOutcome v).join (runBlocks serialBlock (blockOutcome v).terminal ws)))
    calc
      _ = FiniteCoins.expectation b (fun w => next (lowerFirstBlock F w)) := by
        apply congrArg (FiniteCoins.expectation b)
        funext w
        exact ih (blockOutcome (lowerFirstBlock F w)).terminal (fun out => f ((blockOutcome (lowerFirstBlock F w)).join out))
      _ = FiniteCoins.expectation b (fun w => next (serialBlock F w)) := fresh_block_expectation b F next
      _ = _ := rfl

theorem fresh_runBlocks_event {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (P : Result (n + 1) → Prop) :
    FiniteCoins.listExpectation b depth (fun ws => if P (runBlocks lowerFirstBlock F ws) then 1 else 0) =
      FiniteCoins.listExpectation b depth (fun ws => if P (runBlocks serialBlock F ws) then 1 else 0) :=
  fresh_runBlocks_expectation b depth F (fun out => if P out then 1 else 0)

/-- Every sampled lower-first block execution is a completed literal
phase once the uniform cap is reached; this is a proved event of mass one. -/
theorem lowerFirstBlocks_finished_expectation {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws =>
      if (runBlocks lowerFirstBlock F ws).finished = true then 1 else 0) = 1 := by
  apply FiniteCoins.listExpectation_eq_const
  intro ws hw
  exact if_pos (lowerFirstBlocks_finished F ws (by omega))

theorem lowerFirstBlocks_phase_expectation {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (hcap : 2 ^ n ≤ depth) :
    FiniteCoins.listExpectation b depth (fun ws =>
      if Phase F (runBlocks lowerFirstBlock F ws).terminal
          ((runBlocks lowerFirstBlock F ws).pivots.length + 1) then 1 else 0) = 1 := by
  apply FiniteCoins.listExpectation_eq_const
  intro ws hw
  exact if_pos (lowerFirstBlocks_phase F ws (by omega))

/-- The lower result observable depends only on the second lower word
in each candidate pair, for every finite depth and every initial state. -/
theorem lowerFirstBlocks_projection_expectation {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result n → ℝ) :
    FiniteCoins.listExpectation b depth (fun ws => f ((runBlocks lowerFirstBlock F ws).dropLast)) =
      FiniteCoins.listExpectation b depth (fun ws =>
        f (runTape F.dropLast (ws.map (fun w i => blockWord w true i.castSucc)))) := by
  apply FiniteCoins.listExpectation_congr
  intro ws _
  rw [lowerFirstBlocks_dropLast]

end
end SPLP.Window.Fresh
