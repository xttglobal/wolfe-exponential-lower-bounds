/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayWarm

namespace SPLP.Simplex
noncomputable section

/-- Every actual old NNLS major step is reproduced on the full next-level
input, with the exact inserted warm vector and complete minor path. The
output coefficients match canonical states on their maintained supports. -/
theorem replay_major_step (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (ha : ∀ i∈A,0≤a i)
    {B : Finset (Coord k)} {U : Coord k → ℝ} {path : List (Finset (Coord k))}
    (run : NNLSMajorStep (nnlsColumns k) Lift.target A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U path) :
    ∃ (u : Coord k → ℝ) (V : Coord (k+1) → ℝ),
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSMajorStep (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) (replayFullWarm k A a)
        (replayFullSupport k B) V (path.map (replayFullSupport k)) ∧
      (∀ i∈replayFullSupport k B,V i=replayFullWarm k B u i) := by
  obtain ⟨i,hi,hneg,hmin,hcorr⟩ := run
  have hneg' : nnlsPrice k (weightedPoint (vertices k) A a) i<0 := by
    simpa only [canonical_old_gradient k A a hs] using hneg
  have hmin' : ∀ j,nnlsPrice k (weightedPoint (vertices k) A a) i≤
      nnlsPrice k (weightedPoint (vertices k) A a) j := by
    simpa only [canonical_old_gradient k A a hs] using hmin
  have hnew := replay_min_entering k A a hs ha i hneg' hmin'
  have hs' : ∑ j∈insert i A,Function.update a i 0 j=1 := (insert_zero_sum A a i hi).trans hs
  have hc : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) (insert i A)
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) (insert i A) (Function.update a i 0)) B U path := by
    rw [canonicalNNLSWeights_insert _ _ A a i hi]
    exact hcorr
  have old := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k) (nnlsWeight_pos k)
    (insert i A) B (Function.update a i 0) path hs'
    (Lift.scale_pos (weightedPoint (vertices k) (insert i A) (Function.update a i 0)))
  obtain ⟨u,hu⟩ := old.mpr ⟨U,hc⟩
  obtain ⟨V,hV⟩ := (replay_nnls_full_paths_iff k (insert i A) B (Function.update a i 0) path hs').mp ⟨U,hc⟩
  have hcoef := replayFullWarm_coefficients k B u hu.output_projection V hV.output_projection
  have hU := canonicalNNLSWeights_coefficients (vertices k) (vertices_linearIndependent k).affineIndependent
    (nnlsWeight k) (nnlsWeight_pos k) B u hu.output_projection U hc.output_projection
  refine ⟨u,V,hu.output_projection,hu.output_positive,hU,?_,hcoef⟩
  refine ⟨padIndex k i,fun h => hi ((pad_mem_replayFullSupport k A i).mp h),?_,?_,?_⟩
  · rw [replayFullWarm_gradient k A a hs]
    exact hnew.1
  · intro j
    rw [replayFullWarm_gradient k A a hs,replayFullWarm_gradient k A a hs]
    exact hnew.2 j
  · rw [replayFullSupport_insert,replayFullWarm_insert k A a i hi] at hV
    exact hV

/-- Every arbitrary full-input replay correction recovers an old affine
correction and its entire support path. Its actual output coefficients are
also identified, so they can be used in the following major update. -/
theorem replay_full_correction_normalizes (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) {C : Finset (Coord (k+1))} {W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (replayFullSupport k A) (replayFullWarm k A w) C W path) :
    ∃ (B : Finset (Coord k)) (u : Coord k → ℝ) (oldpath : List (Finset (Coord k))),
      C=replayFullSupport k B ∧ path=oldpath.map (replayFullSupport k) ∧
      CorrectionPath (AffineProjectionOn (vertices k)) A w B u oldpath ∧
      (∀ i∈replayFullSupport k B,W i=replayFullWarm k B u i) := by
  have he (D : Finset (Option (Option (Coord k)))) (Z : Coord (k+1) → ℝ) :
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (D.image (replayFamilyIndex k)) Z ↔
        LeastSquaresProjectionOn
          (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target D (Z ∘ replayFamilyIndex k) := by
    rw [Embedding.leastSquaresProjection_image_iff _ _ _ (replayFamilyIndex_injective k),nnlsColumns_comp_replay]
  obtain ⟨D,localpath,hC,hpath,hlocal⟩ := Embedding.correction_path_pullback (replayFamilyIndex k)
    (replayFamilyIndex_injective k) he run (PairExtension.support A) rfl
  simp only [replayFullWarm,Embedding.weights_comp _ (replayFamilyIndex_injective k)] at hlocal
  let z := weightedPoint (vertices k) A w
  have liftiff := Lift.scaled_correction_support_paths_iff (replayFamily k) (replayNNLSWeight k)
    (replayNNLSWeight_pos k) (PairExtension.support A) D
    (PairExtension.weights (replayScale k z) w) localpath (PairExtension.weights_sum A w hs _)
    (Lift.scale_pos (replayPoint k z))
  obtain ⟨v,hv⟩ := liftiff.mpr ⟨W ∘ replayFamilyIndex k,hlocal⟩
  obtain ⟨B,u,ρ,oldpath,_,hold,hD,_,hpaths⟩ := replay_correction_normalizes k hv A rfl w
    (replayScale_bounds k (affine_weights_norm_pos k A w hs)) rfl hs
  have hC' : C=replayFullSupport k B := by rw [hC,hD];rfl
  refine ⟨B,u,oldpath,hC',?_,hold,?_⟩
  · rw [hpath,hpaths,List.map_map]
    rfl
  · have hout := run.output_projection
    rw [hC'] at hout
    exact replayFullWarm_coefficients k B u hold.output_projection W hout

end
end SPLP.Simplex
