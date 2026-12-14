/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstCountLayer

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem naturalGamma_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (hF : NaturalGamma F) :
    NaturalGamma F.dropLast := by
  intro i
  rw [gamma_dropLast, hF i.castSucc]
  rfl

/-- Full call history: current rows and selected support, including the
empty-support growth call. No unused words after growth are recorded. -/
structure CallView (n : ℕ) where
  rows : Rows (Fin n)
  support : Finset (Fin n)

def callHistory {n : ℕ} (F : Rows (Fin n)) : List (Fin n → Bool) → List (CallView n)
  | [] => []
  | τ :: rest =>
      if he : fixedSupport F τ = ∅ then [⟨F, fixedSupport F τ⟩]
      else ⟨F, fixedSupport F τ⟩ :: callHistory (advance F τ he) rest

theorem callHistory_length {n : ℕ} (F : Rows (Fin n)) (tape : List (Fin n → Bool))
    (h : (runTape F tape).finished = true) :
    (callHistory F tape).length = (runTape F tape).pivots.length + 1 := by
  induction tape generalizing F with
  | nil => simp [runTape] at h
  | cons τ rest ih =>
    by_cases he : fixedSupport F τ = ∅
    · simp [callHistory, runTape, he]
    · have hh : (runTape (advance F τ he) rest).finished = true := by
        simpa only [runTape, dif_neg he] using h
      simpa only [callHistory, runTape, dif_neg he, List.length_cons] using
        congrArg (fun k : ℕ => k + 1) (ih _ hh)

/-- Concrete full lower-history fibres, with no reduction to endpoint
observations, are independent of the initial top decision. -/
theorem initialTop_history_mass {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (history : List (CallView (n + 1))) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      callHistory F.dropLast (lowerDrivingTape w) = history ∧ TopSelected F (fun i => w (0, i))) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        callHistory F.dropLast (lowerDrivingTape w) = history) :=
  initialTop_mass b depth F hF (fun tape => callHistory F.dropLast tape = history)

def blockWords {depth n : ℕ} (w : BlockCoinIndex depth n → Bool) : List (BlockIndex n → Bool) :=
  List.ofFn (fun t i => w (t, i))

theorem map_blockWords_lowerDrivingTape {depth n : ℕ} (w : BlockCoinIndex depth n → Bool) :
    (blockWords w).map (fun v i => blockWord v true i.castSucc) = lowerDrivingTape w := by
  simp [blockWords, lowerDrivingTape, List.map_ofFn, blockWord, Function.comp_def]

/-- Pointwise J_N = J_lower + B on the same flat finite sample space
where full-lower-history independence of B has been proved. -/
theorem flat_firstCount_recursion {depth n : ℕ} (F : Rows (Fin (n + 2)))
    (hF : NaturalGamma F) (w : BlockCoinIndex depth (n + 1) → Bool) :
    firstCount (runBlocks lowerFirstBlock F (blockWords w)).pivots =
      firstCount (runTape F.dropLast (lowerDrivingTape w)).pivots +
      (if w (initialTopIndex depth (n + 1)) = true then 1 else 0) := by
  rw [← map_blockWords_lowerDrivingTape]
  by_cases ht : w (0, false, Fin.last (n + 1)) = true <;>
    simpa [blockWords, List.ofFn_succ, initialTopIndex, ht] using
      lowerFirstBlocks_firstCount_natural F hF (fun i => w (0, i))
        (List.ofFn (fun t : Fin depth => fun i => w (t.succ, i)))

theorem flat_block_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth + 1) :
    FiniteCoins.expectation b (fun w : BlockCoinIndex depth n → Bool =>
      f (runBlocks lowerFirstBlock F (blockWords w))) =
      FiniteCoins.expectation b (fun w => f (sample n F w)) :=
  (FiniteCoins.expectation_ofFn b (depth + 1) (fun ws => f (runBlocks lowerFirstBlock F ws))).trans
    (lowerFirstBlocks_sample_law b (depth + 1) F f hcap)

theorem flat_lower_sample_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 2))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ (n + 1) ≤ depth + 1) :
    FiniteCoins.expectation b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      f (runTape F.dropLast (lowerDrivingTape w))) =
      FiniteCoins.expectation b (fun w => f (sample n F.dropLast w)) := by
  calc
    _ = FiniteCoins.expectation b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        f ((runBlocks lowerFirstBlock F (blockWords w)).dropLast)) := by
      apply congrArg (FiniteCoins.expectation b)
      funext w
      rw [lowerFirstBlocks_dropLast, map_blockWords_lowerDrivingTape]
    _ = FiniteCoins.expectation b (fun w => f ((sample (n + 1) F w).dropLast)) :=
      flat_block_sample_law b depth F (fun out => f out.dropLast) hcap
    _ = _ := sample_dropLast_law b F f

end
end SPLP.Window.Fresh
