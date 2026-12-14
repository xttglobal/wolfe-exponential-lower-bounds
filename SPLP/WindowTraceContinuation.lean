/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCallTrace

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def traceExpectation {n : ℕ} (b : ℝ) (depth : ℕ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) : ℝ :=
  FiniteCoins.listExpectation b depth (fun ws => f (runCallTrace F ws))

theorem traceExpectation_pad {n : ℕ} (b : ℝ) (depth extra : ℕ)
    (F : Rows (Fin (n + 1))) (f : TracedResult (n + 1) → ℝ) (hcap : 2 ^ n ≤ depth) :
    traceExpectation b (depth + extra) F f = traceExpectation b depth F f := by
  unfold traceExpectation
  rw [FiniteCoins.listExpectation_append]
  apply FiniteCoins.listExpectation_congr
  intro ws hw
  apply FiniteCoins.listExpectation_eq_const
  intro ys _
  rw [runCallTrace_append_of_finished F ws ys (runTape_finishes F ws (by omega))]

def phaseTraceExpectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) : ℝ := traceExpectation b (2 ^ n) F f

theorem phaseTraceExpectation_const {n : ℕ} (b c : ℝ) (F : Rows (Fin (n + 1))) :
    phaseTraceExpectation b F (fun _ => c) = c :=
  FiniteCoins.listExpectation_const b c (2 ^ n)

/-- The proved finite phase cap supplies continuation for full histories,
without introducing a new stopping-time or infinite-process foundation. -/
theorem phaseTraceExpectation_call {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (f : TracedResult (n + 1) → ℝ) :
    phaseTraceExpectation b F f = FiniteCoins.expectation b (fun τ =>
      phaseTraceExpectation b (traceCall F τ).result.terminal (fun out => f ((traceCall F τ).join out))) := by
  calc
    _ = traceExpectation b (2 ^ n + 1) F f := (traceExpectation_pad b (2 ^ n) 1 F f le_rfl).symm
    _ = _ := rfl

def traceContinuation {n : ℕ} (b : ℝ) (f : TracedResult (n + 1) → ℝ)
    (out : TracedResult (n + 1)) : ℝ :=
  phaseTraceExpectation b out.result.terminal (fun tail => f (out.join tail))

theorem traceContinuation_finished {n : ℕ} (b : ℝ) (f : TracedResult (n + 1) → ℝ)
    (out : TracedResult (n + 1)) (hf : out.result.finished = true) :
    traceContinuation b f out = f out := by
  simp [traceContinuation, TracedResult.join_of_finished out _ hf, phaseTraceExpectation_const]

theorem traceContinuation_join {n : ℕ} (b : ℝ) (f : TracedResult (n + 1) → ℝ)
    (a c : TracedResult (n + 1)) :
    traceContinuation b f (a.join c) = traceContinuation b (fun tail => f (a.join tail)) c := by
  cases ha : a.result.finished with
  | false =>
    unfold traceContinuation
    rw [TracedResult.join_terminal_of_unfinished a c ha]
    simp only [TracedResult.join_assoc]
  | true => simp [traceContinuation, TracedResult.join_of_finished a _ ha, phaseTraceExpectation_const]

theorem traceContinuation_call {n : ℕ} (b : ℝ) (f : TracedResult (n + 1) → ℝ)
    (out : TracedResult (n + 1)) :
    traceContinuation b f out = FiniteCoins.expectation b (fun τ =>
      traceContinuation b f (out.join (traceCall out.result.terminal τ))) := by
  simp only [traceContinuation_join]
  exact phaseTraceExpectation_call b out.result.terminal (fun tail => f (out.join tail))

end
end SPLP.Window.Fresh
