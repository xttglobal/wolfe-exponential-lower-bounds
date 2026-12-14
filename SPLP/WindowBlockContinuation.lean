/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshContinuation
import SPLP.WindowBlockPhaseLaw
import SPLP.FiniteCoinWordPairs

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def continuationValue {n : ℕ} (b : ℝ) (f : Result (n + 1) → ℝ) (out : Result (n + 1)) : ℝ :=
  phaseExpectation b out.terminal (fun tail => f (out.join tail))

theorem continuationValue_finished {n : ℕ} (b : ℝ) (f : Result (n + 1) → ℝ)
    (out : Result (n + 1)) (h : out.finished = true) : continuationValue b f out = f out :=
  phaseExpectation_after_finished b out f h

theorem Result.join_terminal_of_unfinished {n : ℕ} (a c : Result n) (h : a.finished = false) :
    (a.join c).terminal = c.terminal := by simp [Result.join, h]

/-- Associative continuation, also valid when the earlier prefix already
finished. In that case both sides reduce to its fixed observable. -/
theorem continuationValue_join {n : ℕ} (b : ℝ) (f : Result (n + 1) → ℝ)
    (a c : Result (n + 1)) :
    continuationValue b f (a.join c) = continuationValue b (fun tail => f (a.join tail)) c := by
  cases ha : a.finished with
  | false =>
    unfold continuationValue
    rw [Result.join_terminal_of_unfinished a c ha]
    simp only [Result.join_assoc]
  | true => simp [continuationValue, Result.join, ha, phaseExpectation_const]

theorem continuationValue_call {n : ℕ} (b : ℝ) (f : Result (n + 1) → ℝ) (out : Result (n + 1)) :
    continuationValue b f out = FiniteCoins.expectation b (fun τ =>
      continuationValue b f (out.join (runTape out.terminal [τ]))) := by
  simp only [continuationValue_join]
  exact phaseExpectation_call b out.terminal (fun tail => f (out.join tail))

@[simp] theorem blockWord_pair_false {n : ℕ} (u v : Fin (n + 1) → Bool) :
    blockWord (FiniteCoins.pairWord u v) false = u := rfl

@[simp] theorem blockWord_pair_true {n : ℕ} (u v : Fin (n + 1) → Bool) :
    blockWord (FiniteCoins.pairWord u v) true = v := rfl

/-- The second call is sampled only in the branch determined by the
first word. Product disintegration and continuation invariance justify
this variable one/two-call consumption exactly. -/
theorem serialBlock_continuation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : Result (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => continuationValue b f (blockOutcome (serialBlock F w))) =
      phaseExpectation b F f := by
  rw [FiniteCoins.expectation_pairWord]
  calc
    _ = FiniteCoins.expectation b (fun τ => continuationValue b f (runTape F [τ])) := by
      apply congrArg (FiniteCoins.expectation b)
      funext τ
      by_cases ht : Fin.last n ∈ fixedSupport F τ
      · simp only [← serialBlock_execution, blockTape, TopSelected, blockWord_pair_false,
          blockWord_pair_true, if_pos ht]
        calc
          _ = FiniteCoins.expectation b (fun υ => continuationValue b f
              ((runTape F [τ]).join (runTape (runTape F [τ]).terminal [υ]))) := by
            apply congrArg (FiniteCoins.expectation b)
            funext υ
            exact congrArg (continuationValue b f) (runTape_append F [τ] [υ])
          _ = _ := (continuationValue_call b f (runTape F [τ])).symm
      · simp only [← serialBlock_execution, blockTape, TopSelected, blockWord_pair_false,
          blockWord_pair_true, if_neg ht, FiniteCoins.expectation_const]
    _ = _ := (phaseExpectation_call b F f).symm

theorem lowerFirstBlock_continuation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : Result (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => continuationValue b f (blockOutcome (lowerFirstBlock F w))) =
      phaseExpectation b F f :=
  (fresh_block_expectation b F (fun v => continuationValue b f (blockOutcome v))).trans
    (serialBlock_continuation b F f)

end
end SPLP.Window.Fresh
