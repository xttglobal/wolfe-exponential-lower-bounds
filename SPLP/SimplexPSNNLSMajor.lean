/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPSGlobalEntering

namespace SPLP.Simplex
noncomputable section

/-- The actual last NNLS update from the p/s state at any level. Padding
preserves the complete correction, not just the final least-squares point. -/
theorem start_ps_nnls_major (k : ℕ) (j : Fin k) :
    (∃ (U : Coord k → ℝ) (path : List (Finset (Coord k))),path.length=2 ∧
      NNLSMajorStep (nnlsColumns k) Lift.target (startPSIndices k j) (startPSNNLSWeights k j)
        (startPairIndices k j) U path) ∧
    (∀ B U path, NNLSMajorStep (nnlsColumns k) Lift.target (startPSIndices k j) (startPSNNLSWeights k j) B U path →
      B=startPairIndices k j ∧ path.length=2) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k)
          (startPSNNLSWeights (k+1) (Fin.last k)) := by
        rw [← startPSIndices_last]
        exact startPSNNLSWeights_projection _ _
      constructor
      · rw [startPSIndices_last,startPairIndices_last]
        exact last_major_exists k _ hW
      · intro B U path hrun
        rw [startPSIndices_last] at hrun
        have h := last_major_unique k _ hW hrun
        exact ⟨h.1.trans (startPairIndices_last k).symm,h.2.1⟩
    · have hprev := ih j
      constructor
      · obtain ⟨U,path,hlen,hstep⟩ := hprev.1
        obtain ⟨u,V,_,_,_,hnew,_⟩ := prefix_major_step k (startPSIndices k j) (startPSRefWeights k j)
          (startPSRefWeights_projection k j) hstep
        have hnew' := hnew.warm_congr (startPSNNLSWeights (k+1) j.castSucc) (startPSNNLSWeights_pad k j)
        rw [prefix_startPSIndices,prefix_startPairIndices] at hnew'
        exact ⟨V,path.map (prefixFullSupport k),by simpa using hlen,hnew'⟩
      · intro B U path hrun
        rw [← prefix_startPSIndices] at hrun
        have hrun' := hrun.warm_congr (prefixFullWarm k (startPSIndices k j) (startPSRefWeights k j))
          (fun i hi => (startPSNNLSWeights_pad k j i hi).symm)
        obtain ⟨B',u',U',path',hB,hpath,_,_,_,hold,_⟩ :=
          prefix_major_step_pullback k (startPSIndices k j) (startPSRefWeights k j)
            (startPSRefWeights_projection k j)
            (by rw [startPSRefWeights_point];exact ⟨some (j,1),(start_ps_unique_nnls_entering k j).1⟩) hrun'
        obtain ⟨hb,hlen⟩ := hprev.2 B' U' path' hold
        exact ⟨by rw [hB,hb,prefix_startPairIndices],by rw [hpath,List.length_map,hlen]⟩

/-- Any actual output on the terminal pair has the exact lifted midpoint,
without constraining the algorithm's choice of coefficient representation. -/
theorem start_pair_nnls_output_point (k : ℕ) (j : Fin k) (U : Coord k → ℝ)
    (hU : LeastSquaresProjectionOn (nnlsColumns k) Lift.target (startPairIndices k j) U) :
    weightedPoint (nnlsColumns k) (startPairIndices k j) U=Lift.spanPoint (startPairReferencePoint k j) := by
  have h := Lift.weighted_projection_point_on (vertices k) (startPairIndices k j) (startPairRefWeights k j)
    (startPairRefWeights_projection k j) (nnlsWeight k) (nnlsWeight_pos k) U hU
  rwa [startPairRefWeights_point] at h

end
end SPLP.Simplex
