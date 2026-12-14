/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTerminalState

namespace SPLP
noncomputable section

/-- Every nonempty finite actual execution ends at an actual positive
least-squares projection, irrespective of its initial coefficients. -/
theorem NNLSTrace.output_projection {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq κ] {p : κ → E} {b : E} {A B : Finset κ} {w u : κ → ℝ}
    {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths) (hne : supports≠[]) :
    LeastSquaresProjectionOn p b B u ∧ ∀ i∈B,0<u i := by
  induction run with
  | nil => exact (hne rfl).elim
  | step major tail ih =>
    cases tail with
    | nil => exact major.output_projection
    | step _ _ => exact ih (by simp)

namespace Simplex

theorem nnls_complete_trace_nonempty (k : ℕ)
    {B : Finset (Coord k)} {U : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B U supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B U i) : supports≠[] := by
  intro h
  cases run with
  | nil => exact Finset.not_nonempty_empty (nnls_terminal_nonempty k ∅ 0 stop)
  | step _ _ => simp at h

/-- The terminal-state classification also applies to the complete old
executions recovered by the separation and replay decompositions. -/
theorem nnls_trace_terminal_state (k : ℕ)
    {B : Finset (Coord k)} {U : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B U supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B U i) :
    B=terminalIndices k ∧ weightedPoint (nnlsColumns k) B U=Lift.spanPoint (optimum k) ∧
      ∀ i∈B,U i=terminalNNLSWeights k i := by
  have h := run.output_projection (nnls_complete_trace_nonempty k run stop)
  exact terminal_nnls_state k B U h.1 h.2 stop

end Simplex
end
end SPLP
