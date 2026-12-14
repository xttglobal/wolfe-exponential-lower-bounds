/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayMajor

namespace SPLP.Simplex
noncomputable section

set_option maxHeartbeats 1200000 in
/-- Every actual major update from a replay state on the full printed input
comes from an old major update. The entering choice is derived from its
minimum gradient, and every minor support and active output coefficient is
recovered from the actual correction. -/
theorem replay_major_step_pullback (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (ha : ∀ i∈A,0≤a i)
    {C : Finset (Coord (k+1))} {W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target
      (replayFullSupport k A) (replayFullWarm k A a) C W path) :
    ∃ (B : Finset (Coord k)) (u U : Coord k → ℝ) (oldpath : List (Finset (Coord k))),
      C=replayFullSupport k B ∧ path=oldpath.map (replayFullSupport k) ∧
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSMajorStep (nnlsColumns k) Lift.target A
        (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U oldpath ∧
      (∀ i∈replayFullSupport k B,W i=replayFullWarm k B u i) := by
  obtain ⟨i,hi,hneg,hmin,hcorr⟩ := run
  have hneg' : nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A a)) i<0 := by
    simpa only [replayFullWarm_gradient k A a hs] using hneg
  have hmin' : ∀ j,nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A a)) i≤
      nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A a)) j := by
    simpa only [replayFullWarm_gradient k A a hs] using hmin
  have hold : ∃ j : Coord k,i=padIndex k j := by
    rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | rfl | rfl
    · exact ⟨j,rfl⟩
    · exact False.elim ((not_lt_of_ge
        (nnlsPrice_nonneg _ _ _ (replay_p_excess_pos k A a hs ha).le)) hneg')
    · exact False.elim ((not_lt_of_ge
        (nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ false).ge)) hneg')
    · exact False.elim ((not_lt_of_ge
        (nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k _ true).ge)) hneg')
  obtain ⟨j,rfl⟩ := hold
  have hj : j∉A := fun h => hi ((pad_mem_replayFullSupport k A j).mpr h)
  have hf := replayPriceFactor_pos k (affine_weights_norm_pos k A a hs)
  have hnegative : nnlsPrice k (weightedPoint (vertices k) A a) j<0 := by
    rw [replay_nnlsPrice_old] at hneg'
    nlinarith
  have hminimum (l : Coord k) : nnlsPrice k (weightedPoint (vertices k) A a) j≤
      nnlsPrice k (weightedPoint (vertices k) A a) l := by
    have h := hmin' (padIndex k l)
    rw [replay_nnlsPrice_old,replay_nnlsPrice_old] at h
    nlinarith
  have hs' : ∑ i∈insert j A,Function.update a j 0 i=1 := (insert_zero_sum A a j hj).trans hs
  have hc : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (replayFullSupport k (insert j A)) (replayFullWarm k (insert j A) (Function.update a j 0)) C W path := by
    rw [replayFullSupport_insert,replayFullWarm_insert k A a j hj]
    exact hcorr
  obtain ⟨B,u,oldpath,hC,hpath,hu,hW⟩ :=
    replay_full_correction_normalizes k (insert j A) (Function.update a j 0) hs' hc
  have liftiff := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) (insert j A) B (Function.update a j 0) oldpath hs'
    (Lift.scale_pos (weightedPoint (vertices k) (insert j A) (Function.update a j 0)))
  obtain ⟨U,hU⟩ := liftiff.mp ⟨u,hu⟩
  have hcoef := canonicalNNLSWeights_coefficients (vertices k)
    (vertices_linearIndependent k).affineIndependent (nnlsWeight k) (nnlsWeight_pos k)
    B u hu.output_projection U hU.output_projection
  refine ⟨B,u,U,oldpath,hC,hpath,hu.output_projection,hu.output_positive,hcoef,?_,hW⟩
  refine ⟨j,hj,?_,?_,?_⟩
  · rw [canonical_old_gradient k A a hs]
    exact hnegative
  · intro l
    rw [canonical_old_gradient k A a hs,canonical_old_gradient k A a hs]
    exact hminimum l
  · change CorrectionPath _ (insert j A)
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) (insert j A) (Function.update a j 0)) B U oldpath at hU
    rw [canonicalNNLSWeights_insert _ _ A a j hj] at hU
    exact hU

end
end SPLP.Simplex
