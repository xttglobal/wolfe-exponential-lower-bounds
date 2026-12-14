/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTapeComposition
import SPLP.FiniteCoinListAppend

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem Result.join_assoc {n : ℕ} (a b c : Result n) :
    (a.join b).join c = a.join (b.join c) := by
  cases ha : a.finished <;> cases hb : b.finished <;>
    simp [Result.join, ha, hb, List.append_assoc]

def callExpectation {n : ℕ} (b : ℝ) (depth : ℕ) (F : Rows (Fin (n + 1)))
    (f : Result (n + 1) → ℝ) : ℝ :=
  FiniteCoins.listExpectation b depth (fun ws => f (runTape F ws))

/-- Once the uniform phase cap has been reached, independently sampled
extra calls have no effect on any observable of the complete result. -/
theorem callExpectation_pad {n : ℕ} (b : ℝ) (depth extra : ℕ)
    (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    callExpectation b (depth + extra) F f = callExpectation b depth F f := by
  unfold callExpectation
  rw [FiniteCoins.listExpectation_append]
  apply FiniteCoins.listExpectation_congr
  intro ws hw
  apply FiniteCoins.listExpectation_eq_const
  intro ys _
  rw [runTape_append_of_finished F ws ys (runTape_finishes F ws (by omega))]

/-- The same finite horizon works for every triangular state, allowing
a one-call recursion without an unbounded stopping-time construction. -/
def phaseExpectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) : ℝ :=
  callExpectation b (2 ^ n) F f

theorem phaseExpectation_const {n : ℕ} (b c : ℝ) (F : Rows (Fin (n + 1))) :
    phaseExpectation b F (fun _ => c) = c :=
  FiniteCoins.listExpectation_const b c (2 ^ n)

/-- Exact one-call continuation identity. The continuation again uses
the uniform completed horizon; padding invariance justifies its reuse. -/
theorem phaseExpectation_call {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (f : Result (n + 1) → ℝ) :
    phaseExpectation b F f = FiniteCoins.expectation b (fun τ =>
      phaseExpectation b (runTape F [τ]).terminal (fun out => f ((runTape F [τ]).join out))) := by
  calc
    _ = callExpectation b (2 ^ n + 1) F f := (callExpectation_pad b (2 ^ n) 1 F f le_rfl).symm
    _ = _ := by
      change FiniteCoins.expectation b (fun τ => FiniteCoins.listExpectation b (2 ^ n)
        (fun ws => f (runTape F (τ :: ws)))) = _
      apply congrArg (FiniteCoins.expectation b)
      funext τ
      unfold phaseExpectation callExpectation
      apply FiniteCoins.listExpectation_congr
      intro ws _
      exact congrArg f (runTape_append F [τ] ws)

theorem phaseExpectation_after_finished {n : ℕ} (b : ℝ) (out : Result (n + 1))
    (f : Result (n + 1) → ℝ) (h : out.finished = true) :
    phaseExpectation b out.terminal (fun tail => f (out.join tail)) = f out := by
  simpa [Result.join, h] using phaseExpectation_const b (f out) out.terminal

end
end SPLP.Window.Fresh
