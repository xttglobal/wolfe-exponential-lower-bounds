/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTransitionLabels
import SPLP.SimplexInitialEntering

namespace SPLP.Simplex
noncomputable section

theorem padded_terminal_gradient (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W) (i : Coord (k+1)) :
    nnlsGradient (nnlsColumns (k+1)) Lift.target (prefixFullSupport k (terminalIndices k)) W i=
      nnlsPrice (k+1) (pad k (optimum k)) i := by
  unfold nnlsGradient
  rw [padded_terminal_nnls_point k W hW]
  rfl

/-- Every actual first correction accepts immediately on the full input,
independently of inactive coefficients or projection choices. -/
theorem first_full_correction_unique (k : ℕ)
    {B : Finset (Coord (k+1))} {w W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (firstFullSupport k) w B W path) :
    B=firstFullSupport k ∧ path=[firstFullSupport k] ∧
      ∀ i∈firstFullSupport k,W i=firstFullNNLSWeights k i := by
  cases run with
  | accept hW _ => exact ⟨rfl,rfl,first_full_nnls_coefficients k W hW⟩
  | delete hZ hbad _ _ _ =>
    obtain ⟨i,hi,hzi⟩ := hbad
    rw [first_full_nnls_coefficients k _ hZ i hi] at hzi
    exact (not_lt_of_ge hzi (first_full_nnls_positive k i hi)).elim

/-- The first transition is an actual major step from any completed old
terminal support, using its unchanged stored coefficients. -/
theorem first_major_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W) :
    NNLSMajorStep (nnlsColumns (k+1)) Lift.target (prefixFullSupport k (terminalIndices k)) W
      (firstFullSupport k) (firstFullNNLSWeights k) [firstFullSupport k] := by
  refine ⟨newPIndex k,newP_not_prefix_terminal k,?_,?_,?_⟩
  · rw [padded_terminal_gradient k W hW]
    exact (initial_unique_nnls_entering k).1
  · intro i
    rw [padded_terminal_gradient k W hW,padded_terminal_gradient k W hW]
    by_cases hi : i=newPIndex k
    · subst i;exact le_rfl
    · exact ((initial_unique_nnls_entering k).2 i hi).le
  · rw [← firstFullSupport_eq]
    exact .accept (first_full_nnls_projection k) (first_full_nnls_positive k)

/-- Every legal first major update has the stated support, single minor
projection, physical point and active coefficients. -/
theorem first_major_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W B U path) :
    B=firstFullSupport k ∧ path=[firstFullSupport k] ∧
      weightedPoint (nnlsColumns (k+1)) B U=Lift.spanPoint (firstPoint k) ∧
      ∀ i∈firstFullSupport k,U i=firstFullNNLSWeights k i := by
  obtain ⟨i,_,_,hmin,hcorr⟩ := run
  have hi : i=newPIndex k := by
    by_contra hn
    have h := hmin (newPIndex k)
    rw [padded_terminal_gradient k W hW,padded_terminal_gradient k W hW] at h
    exact (not_lt_of_ge h ((initial_unique_nnls_entering k).2 i hn))
  subst i
  rw [← firstFullSupport_eq] at hcorr
  obtain ⟨hB,hpath,hU⟩ := first_full_correction_unique k hcorr
  refine ⟨hB,hpath,?_,hU⟩
  have hp := hcorr.output_projection
  rw [hB] at hp ⊢
  exact first_full_nnls_point k U hp

theorem first_full_gradient (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W)
    (i : Coord (k+1)) :
    nnlsGradient (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W i=
      nnlsPrice (k+1) (firstPoint k) i := by
  unfold nnlsGradient
  rw [first_full_nnls_point k W hW]
  rfl

end
end SPLP.Simplex
