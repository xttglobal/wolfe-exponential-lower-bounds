/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetLabels

namespace SPLP.Simplex
noncomputable section

theorem reset_major_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W) :
    ∃ (U : Coord (k+1) → ℝ) (path : List (Finset (Coord (k+1)))),path.length=2 ∧
      NNLSMajorStep (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W (psFullSupport k) U path := by
  obtain ⟨U,path,hlen,hcorr⟩ := reset_full_correction_exists k W hW
  refine ⟨U,path,hlen,newSIndex k,newS_not_firstFullSupport k,?_,?_,?_⟩
  · rw [first_full_gradient k W hW]
    exact (firstPoint_unique_nnls_entering k).1
  · intro i
    rw [first_full_gradient k W hW,first_full_gradient k W hW]
    by_cases hi : i=newSIndex k
    · subst i;exact le_rfl
    · exact ((firstPoint_unique_nnls_entering k).2 i hi).le
  · rwa [resetFullSupport_eq] at hcorr

theorem reset_major_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ} {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W B U path) :
    B=psFullSupport k ∧ weightedPoint (nnlsColumns (k+1)) B U=Lift.spanPoint (psPoint k) := by
  obtain ⟨i,_,_,hmin,hcorr⟩ := run
  have hi : i=newSIndex k := by
    by_contra hn
    have h := hmin (newSIndex k)
    rw [first_full_gradient k W hW,first_full_gradient k W hW] at h
    exact not_lt_of_ge h ((firstPoint_unique_nnls_entering k).2 i hn)
  subst i
  rw [← resetFullSupport_eq] at hcorr
  exact reset_full_correction_unique k W hW hcorr

def psFullRefWeights (k : ℕ) : Coord (k+1) → ℝ :=
  Embedding.weights (resetFamilyIndex k) (resetPairWeights k)

theorem ps_full_projection (k : ℕ) :
    AffineProjectionOn (vertices (k+1)) (psFullSupport k) (psFullRefWeights k) := by
  rw [psFullSupport,Embedding.affineProjection_image_iff _ _ (resetFamilyIndex_injective k),
    psFullRefWeights,Embedding.weights_comp _ (resetFamilyIndex_injective k),← resetFamily_eq]
  exact reset_pair_projection_certificate k

theorem ps_full_point (k : ℕ) :
    weightedPoint (vertices (k+1)) (psFullSupport k) (psFullRefWeights k)=psPoint k := by
  rw [psFullSupport,Embedding.weightedPoint_image _ _ (resetFamilyIndex_injective k),
    psFullRefWeights,Embedding.weights_comp _ (resetFamilyIndex_injective k),← resetFamily_eq]
  rfl

theorem ps_full_nnls_point (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W) :
    weightedPoint (nnlsColumns (k+1)) (psFullSupport k) W=Lift.spanPoint (psPoint k) := by
  have h := Lift.weighted_projection_point_on (vertices (k+1)) _ _ (ps_full_projection k)
    (nnlsWeight (k+1)) (nnlsWeight_pos (k+1)) W hW
  rw [ps_full_point] at h
  exact h

theorem ps_full_nnls_coefficients (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W) :
    ∀ i∈resetPair k,W (resetFamilyIndex k i)=
      Lift.scale (psPoint k)*resetPairWeights k i/resetNNLSWeight k i := by
  have h := (reset_full_projection_iff k (resetPair k) W).mp hW
  exact Lift.weighted_projection_coefficients_on (resetFamily k)
    (resetFamily_linearIndependent k).affineIndependent _ _ (reset_pair_projection_certificate k)
    (resetNNLSWeight k) (resetNNLSWeight_pos k) (W ∘ resetFamilyIndex k) h

theorem ps_full_gradient (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W)
    (i : Coord (k+1)) : nnlsGradient (nnlsColumns (k+1)) Lift.target (psFullSupport k) W i=
      nnlsPrice (k+1) (psPoint k) i := by
  unfold nnlsGradient
  rw [ps_full_nnls_point k W hW]
  rfl

end
end SPLP.Simplex
