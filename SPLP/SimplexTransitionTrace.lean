/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastMajor
import SPLP.SimplexReplayRun

namespace SPLP.Simplex
noncomputable section

/-- No terminal execution can stop before the forced three-transition
sequence. Every such continuation reaches the pair and keeps the exact
actual remainder, with all minor paths accounted for. -/
theorem three_transition_trace_split (k : ℕ)
    {X C : Finset (Coord (k+1))} {W Z : Coord (k+1) → ℝ}
    {supports : List (Finset (Coord (k+1)))} {paths : List (List (Finset (Coord (k+1))))}
    (run : NNLSTrace (nnlsColumns (k+1)) Lift.target X W C Z supports paths)
    (hX : X=prefixFullSupport k (terminalIndices k))
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target X W)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns (k+1)) Lift.target C Z i) :
    ∃ (U : Coord (k+1) → ℝ) (p₁ p₂ p₃ : List (Finset (Coord (k+1))))
      (restSupports : List (Finset (Coord (k+1)))) (restPaths : List (List (Finset (Coord (k+1))))),
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) U ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) U C Z restSupports restPaths ∧
      supports=firstFullSupport k::psFullSupport k::replayFullSupport k ∅::restSupports ∧
      paths=p₁::p₂::p₃::restPaths ∧ p₁=[firstFullSupport k] ∧ p₃.length=2 := by
  cases run with
  | nil =>
    rw [hX] at hW stop
    have h := stop (newPIndex k)
    rw [padded_terminal_gradient k _ hW] at h
    exact (not_lt_of_ge h (initial_unique_nnls_entering k).1).elim
  | @step X W B V C Z p₁ supports paths first tail =>
    rw [hX] at hW first
    obtain ⟨hB,hp₁,_,_⟩ := first_major_unique k W hW first
    have hV := first.output_projection.1
    rw [hB] at hV
    cases tail with
    | nil =>
      rw [hB] at stop
      have h := stop (newSIndex k)
      rw [first_full_gradient k _ hV] at h
      exact (not_lt_of_ge h (firstPoint_unique_nnls_entering k).1).elim
    | @step B V D T C Z p₂ supports paths reset tail =>
      rw [hB] at reset
      obtain ⟨hD,_⟩ := reset_major_unique k V hV reset
      have hT := reset.output_projection.1
      rw [hD] at hT
      cases tail with
      | nil =>
        rw [hD] at stop
        have h := stop (newRIndex k)
        rw [ps_full_gradient k _ hT] at h
        exact (not_lt_of_ge h (psPoint_unique_nnls_entering k).1).elim
      | @step D T E U C Z p₃ supports paths last tail =>
        rw [hD] at last
        obtain ⟨hE,hp₃,_⟩ := last_major_unique k T hT last
        have hU := last.output_projection.1
        rw [hE] at hU tail
        exact ⟨U,p₁,p₂,p₃,supports,paths,hU,tail,by rw [hB,hD,hE],rfl,hp₁,hp₃⟩

end
end SPLP.Simplex
