/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastLabels

namespace SPLP.Simplex
noncomputable section

theorem last_major_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W) :
    ∃ (U : Coord (k+1) → ℝ) (path : List (Finset (Coord (k+1)))),path.length=2 ∧
      NNLSMajorStep (nnlsColumns (k+1)) Lift.target (psFullSupport k) W (replayFullSupport k ∅) U path := by
  obtain ⟨U,path,hlen,hcorr⟩ := last_full_correction_exists k W hW
  refine ⟨U,path,hlen,newRIndex k,newR_not_psFullSupport k,?_,?_,?_⟩
  · rw [ps_full_gradient k W hW]
    exact (psPoint_unique_nnls_entering k).1
  · intro i
    rw [ps_full_gradient k W hW,ps_full_gradient k W hW]
    by_cases hi : i=newRIndex k
    · subst i;exact le_rfl
    · exact ((psPoint_unique_nnls_entering k).2 i hi).le
  · rwa [lastFullSupport_eq] at hcorr

theorem last_major_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ} {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target (psFullSupport k) W B U path) :
    B=replayFullSupport k ∅ ∧ path.length=2 ∧
      weightedPoint (nnlsColumns (k+1)) B U=Lift.spanPoint (lastPoint k) := by
  obtain ⟨i,_,_,hmin,hcorr⟩ := run
  have hi : i=newRIndex k := by
    by_contra hn
    have h := hmin (newRIndex k)
    rw [ps_full_gradient k W hW,ps_full_gradient k W hW] at h
    exact not_lt_of_ge h ((psPoint_unique_nnls_entering k).2 i hn)
  subst i
  rw [← lastFullSupport_eq] at hcorr
  exact last_full_correction_unique k W hW hcorr

/-- The three actual major transitions compose with their actual output
weights, ending at a completed pair state from which replay can continue. -/
theorem three_transition_trace_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W) :
    ∃ (U : Coord (k+1) → ℝ) (paths : List (List (Finset (Coord (k+1))))),
      NNLSTrace (nnlsColumns (k+1)) Lift.target (prefixFullSupport k (terminalIndices k)) W
        (replayFullSupport k ∅) U [firstFullSupport k,psFullSupport k,replayFullSupport k ∅] paths ∧
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) U := by
  have hfirst := first_major_exists k W hW
  obtain ⟨V,p₂,_,hreset⟩ := reset_major_exists k _ hfirst.output_projection.1
  obtain ⟨U,p₃,_,hlast⟩ := last_major_exists k V hreset.output_projection.1
  exact ⟨U,[[firstFullSupport k],p₂,p₃],.step hfirst (.step hreset (.step hlast .nil)),
    hlast.output_projection.1⟩

end
end SPLP.Simplex
