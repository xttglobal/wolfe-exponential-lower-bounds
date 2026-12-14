/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPrefixStates

namespace SPLP.Simplex
noncomputable section

theorem prefix_major_step (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a)
    {B : Finset (Coord k)} {U : Coord k → ℝ} {path : List (Finset (Coord k))}
    (run : NNLSMajorStep (nnlsColumns k) Lift.target A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U path) :
    ∃ (u : Coord k → ℝ) (V : Coord (k+1) → ℝ),
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSMajorStep (nnlsColumns (k+1)) Lift.target (prefixFullSupport k A) (prefixFullWarm k A a)
        (prefixFullSupport k B) V (path.map (prefixFullSupport k)) ∧
      (∀ i∈prefixFullSupport k B,V i=prefixFullWarm k B u i) := by
  obtain ⟨i,hi,hneg,hmin,hcorr⟩ := run
  have hneg' : nnlsPrice k (weightedPoint (vertices k) A a) i<0 := by
    simpa only [canonical_old_gradient k A a ha.1] using hneg
  have hmin' : ∀ j,nnlsPrice k (weightedPoint (vertices k) A a) i ≤
      nnlsPrice k (weightedPoint (vertices k) A a) j := by
    simpa only [canonical_old_gradient k A a ha.1] using hmin
  have hnew := padded_min_entering k A a ha i hneg' hmin'
  have hs' : ∑ j∈insert i A,Function.update a i 0 j=1 := (insert_zero_sum A a i hi).trans ha.1
  have hc : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) (insert i A)
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) (insert i A) (Function.update a i 0)) B U path := by
    rw [canonicalNNLSWeights_insert _ _ A a i hi]
    exact hcorr
  have old := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k) (nnlsWeight_pos k)
    (insert i A) B (Function.update a i 0) path hs'
    (Lift.scale_pos (weightedPoint (vertices k) (insert i A) (Function.update a i 0)))
  obtain ⟨u,hu⟩ := old.mpr ⟨U,hc⟩
  obtain ⟨V,hV⟩ := (prefix_nnls_full_paths_iff k (insert i A) B (Function.update a i 0) path hs').mp ⟨U,hc⟩
  have hcoef := prefixFullWarm_coefficients k B u hu.output_projection V hV.output_projection
  have hU := canonicalNNLSWeights_coefficients (vertices k) (vertices_linearIndependent k).affineIndependent
    (nnlsWeight k) (nnlsWeight_pos k) B u hu.output_projection U hc.output_projection
  refine ⟨u,V,hu.output_projection,hu.output_positive,hU,?_,hcoef⟩
  refine ⟨padIndex k i,fun h => hi ((pad_mem_prefixFullSupport k A i).mp h),?_,?_,?_⟩
  · rw [prefixFullWarm_gradient k A a ha.1]
    exact hnew.1
  · intro j
    rw [prefixFullWarm_gradient k A a ha.1,prefixFullWarm_gradient k A a ha.1]
    exact hnew.2 j
  · rw [prefixFullSupport_insert,prefixFullWarm_insert k A a i hi] at hV
    exact hV

/-- Every arbitrary full-input correction confined to padded old labels
recovers the old correction and its entire minor-support path. -/
theorem prefix_full_correction_normalizes (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) {C : Finset (Coord (k+1))} {W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (prefixFullSupport k A) (prefixFullWarm k A a) C W path) :
    ∃ (B : Finset (Coord k)) (u : Coord k → ℝ) (oldpath : List (Finset (Coord k))),
      C=prefixFullSupport k B ∧ path=oldpath.map (prefixFullSupport k) ∧
      CorrectionPath (AffineProjectionOn (vertices k)) A a B u oldpath ∧
      (∀ i∈prefixFullSupport k B,W i=prefixFullWarm k B u i) := by
  have he (D : Finset (Coord k)) (Z : Coord (k+1) → ℝ) :
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (D.image (padIndex k)) Z ↔
        LeastSquaresProjectionOn
          (Diagonal.columns (nnlsWeight k) (Lift.column ∘ (pad k ∘ vertices k))) Lift.target D (Z ∘ padIndex k) := by
    rw [Embedding.leastSquaresProjection_image_iff _ _ _ (padIndex_injective k),nnlsColumns_comp_pad]
  obtain ⟨B,oldpath,hC,hpath,hlocal⟩ := Embedding.correction_path_pullback (padIndex k)
    (padIndex_injective k) he run A rfl
  simp only [prefixFullWarm,Embedding.weights_comp _ (padIndex_injective k)] at hlocal
  have liftiff := Lift.scaled_correction_support_paths_iff (pad k ∘ vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) A B a oldpath hs (Lift.scale_pos (weightedPoint (vertices k) A a))
  obtain ⟨u,hu⟩ := liftiff.mpr ⟨W ∘ padIndex k,hlocal⟩
  have hold := ((padTransfer k).correctionPath_iff (vertices k) A B a u oldpath).mp hu
  refine ⟨B,u,oldpath,hC,hpath,hold,?_⟩
  have hout := run.output_projection
  rw [hC] at hout
  exact prefixFullWarm_coefficients k B u hold.output_projection W hout

/-- While the old stopping test fails, every actual full-input major step
is an old step. No entering label or correction schedule is assumed. -/
theorem prefix_major_step_pullback (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a)
    (hnegative : ∃ i,nnlsPrice k (weightedPoint (vertices k) A a) i<0)
    {C : Finset (Coord (k+1))} {W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k A) (prefixFullWarm k A a) C W path) :
    ∃ (B : Finset (Coord k)) (u U : Coord k → ℝ) (oldpath : List (Finset (Coord k))),
      C=prefixFullSupport k B ∧ path=oldpath.map (prefixFullSupport k) ∧
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSMajorStep (nnlsColumns k) Lift.target A
        (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U oldpath ∧
      (∀ i∈prefixFullSupport k B,W i=prefixFullWarm k B u i) := by
  obtain ⟨i,hi,_,hmin,hcorr⟩ := run
  have hmin' : ∀ j,nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) i ≤
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) j := by
    simpa only [prefixFullWarm_gradient k A a ha.1] using hmin
  obtain ⟨j,rfl,hnegative',hminimum⟩ := padded_entering_old k A a ha hnegative i hmin'
  have hj : j∉A := fun h => hi ((pad_mem_prefixFullSupport k A j).mpr h)
  have hs' : ∑ i∈insert j A,Function.update a j 0 i=1 := (insert_zero_sum A a j hj).trans ha.1
  have hc : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (prefixFullSupport k (insert j A)) (prefixFullWarm k (insert j A) (Function.update a j 0)) C W path := by
    rw [prefixFullSupport_insert,prefixFullWarm_insert k A a j hj]
    exact hcorr
  obtain ⟨B,u,oldpath,hC,hpath,hu,hW⟩ :=
    prefix_full_correction_normalizes k (insert j A) (Function.update a j 0) hs' hc
  have liftiff := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) (insert j A) B (Function.update a j 0) oldpath hs'
    (Lift.scale_pos (weightedPoint (vertices k) (insert j A) (Function.update a j 0)))
  obtain ⟨U,hU⟩ := liftiff.mp ⟨u,hu⟩
  have hcoef := canonicalNNLSWeights_coefficients (vertices k)
    (vertices_linearIndependent k).affineIndependent (nnlsWeight k) (nnlsWeight_pos k)
    B u hu.output_projection U hU.output_projection
  refine ⟨B,u,U,oldpath,hC,hpath,hu.output_projection,hu.output_positive,hcoef,?_,hW⟩
  refine ⟨j,hj,?_,?_,?_⟩
  · rw [canonical_old_gradient k A a ha.1]
    exact hnegative'
  · intro l
    rw [canonical_old_gradient k A a ha.1,canonical_old_gradient k A a ha.1]
    exact hminimum l
  · change CorrectionPath _ (insert j A)
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) (insert j A) (Function.update a j 0)) B U oldpath at hU
    rw [canonicalNNLSWeights_insert _ _ A a j hj] at hU
    exact hU

end
end SPLP.Simplex
