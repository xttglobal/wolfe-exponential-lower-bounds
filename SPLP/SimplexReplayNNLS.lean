/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayStart

namespace SPLP.Simplex
noncomputable section

/-- Identification of every actual least-squares projection at a replay
support with the lifted transformed old affine minimum. -/
theorem replay_nnls_projection_point (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) (W : Option (Option (Coord k)) → ℝ)
    (hW : LeastSquaresProjectionOn
      (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target
      (PairExtension.support A) W) :
    weightedPoint (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k))
      (PairExtension.support A) W=Lift.spanPoint (replayPoint k (weightedPoint (vertices k) A w)) := by
  have h := Lift.weighted_projection_point_on (replayFamily k) (PairExtension.support A)
    (PairExtension.weights (replayScale k (weightedPoint (vertices k) A w)) w)
    (replay_projection k A w hw) (replayNNLSWeight k) (replayNNLSWeight_pos k) W hW
  rwa [replay_weights_point] at h

def replayInitialNNLSWarm (k : ℕ) : Option (Option (Coord k)) → ℝ :=
  Diagonal.weights (replayNNLSWeight k) (Projective.weights (Lift.scale (lastPoint k))
    (PairExtension.weights 0 (replayInitialWeights k)))

theorem replayInitialNNLSWarm_point (k : ℕ) :
    weightedPoint (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k))
      (replayInitialSupport k) (replayInitialNNLSWarm k)=Lift.spanPoint (lastPoint k) := by
  have hp : weightedPoint (replayFamily k) (replayInitialSupport k)
      (PairExtension.weights 0 (replayInitialWeights k))=lastPoint k := by
    rw [replayInitialSupport,replay_weights_point]
    simp
  unfold replayInitialNNLSWarm
  rw [Diagonal.weightedPoint_eq (replayNNLSWeight k) (replayNNLSWeight_pos k),← hp]
  exact Lift.weighted_lifted_point (replayFamily k)
    (PairExtension.weights_sum {none} (replayInitialWeights k) (replayInitialWeights_sum k) 0)

/-- The initial replay NNLS warm state preserves exactly the r and s
coefficients from the preceding completed last transition, and every old
coefficient starts at zero. -/
theorem replayInitialNNLSWarm_from_last (k : ℕ)
    {B : Finset (Fin 3)} {W : Fin 3 → ℝ} {path : List (Finset (Fin 3))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) Lift.target)
      Finset.univ (printedLastWarm k) B W path) :
    replayInitialNNLSWarm k none=W 2 ∧ replayInitialNNLSWarm k (some none)=W 1 ∧
      ∀ i : Coord k,replayInitialNNLSWarm k (some (some i))=0 := by
  have hX := run.output_projection
  rw [(last_nnls_correction_unique k run).1] at hX
  have he := Lift.weighted_projection_coefficients_on (lastFamily k) (lastFamily_affineIndependent k)
    lastPair lastProjectionWeights (last_pair_projection k) (lastNNLSWeight k) (lastNNLSWeight_pos k) W hX
  rw [lastProjectionWeights_pair_point] at he
  have hr := he 1 (by simp [lastPair])
  have hs := he 2 (by simp [lastPair])
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    simp [replayInitialNNLSWarm,Diagonal.weights,Projective.weights,PairExtension.weights,
      lastProjectionWeights,replayNNLSWeight,replayFamilyIndex,newSIndex,lastNNLSWeight]
  · rw [hr]
    simp [replayInitialNNLSWarm,Diagonal.weights,Projective.weights,PairExtension.weights,
      lastProjectionWeights,replayNNLSWeight,replayFamilyIndex,newRIndex,lastNNLSWeight]
  · intro i
    simp [replayInitialNNLSWarm,Diagonal.weights,Projective.weights,PairExtension.weights]

theorem replay_initial_nnls_correction_unique (k : ℕ)
    {B : Finset (Option (Option (Coord k)))} {W : Option (Option (Coord k)) → ℝ}
    {path : List (Finset (Option (Option (Coord k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target)
      (replayInitialSupport k) (replayInitialNNLSWarm k) B W path) :
    B=replayInitialSupport k ∧ path.length=1 := by
  have he := Lift.scaled_correction_support_paths_iff (replayFamily k) (replayNNLSWeight k)
    (replayNNLSWeight_pos k) (replayInitialSupport k) B
    (PairExtension.weights 0 (replayInitialWeights k)) path
    (PairExtension.weights_sum {none} (replayInitialWeights k) (replayInitialWeights_sum k) 0)
    (Lift.scale_pos (lastPoint k))
  obtain ⟨u,hu⟩ := he.mpr ⟨W,run⟩
  exact ⟨(replay_initial_correction_unique k hu.to_minor).1,(replay_initial_correction_unique k hu.to_minor).2.1⟩

theorem replay_initial_nnls_correction_exists (k : ℕ) :
    ∃ (W : Option (Option (Coord k)) → ℝ) (path : List (Finset (Option (Option (Coord k))))),
      path.length=1 ∧ CorrectionPath
        (LeastSquaresProjectionOn (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target)
        (replayInitialSupport k) (replayInitialNNLSWarm k) (replayInitialSupport k) W path := by
  obtain ⟨path,hlen,hpath⟩ := (replay_initial_correction_exists k).exists_path
  have he := Lift.scaled_correction_support_paths_iff (replayFamily k) (replayNNLSWeight k)
    (replayNNLSWeight_pos k) (replayInitialSupport k) (replayInitialSupport k)
    (PairExtension.weights 0 (replayInitialWeights k)) path
    (PairExtension.weights_sum {none} (replayInitialWeights k) (replayInitialWeights_sum k) 0)
    (Lift.scale_pos (lastPoint k))
  obtain ⟨W,hW⟩ := he.mp ⟨replayInitialProjection k,hpath⟩
  exact ⟨W,path,hlen,hW⟩

theorem replay_initial_nnls_output_point (k : ℕ)
    {B : Finset (Option (Option (Coord k)))} {W : Option (Option (Coord k)) → ℝ}
    {path : List (Finset (Option (Option (Coord k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target)
      (replayInitialSupport k) (replayInitialNNLSWarm k) B W path) :
    weightedPoint (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) B W=
      Lift.spanPoint (replayPoint k (base k)) := by
  have hX := run.output_projection
  rw [(replay_initial_nnls_correction_unique k run).1] at hX ⊢
  have h := replay_nnls_projection_point k {none} (replayInitialWeights k)
    (replayInitialWeights_projection k) W hX
  rwa [replayInitialWeights_point] at h

end
end SPLP.Simplex
