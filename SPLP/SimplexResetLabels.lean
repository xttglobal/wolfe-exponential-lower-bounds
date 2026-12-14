/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexFirstMajor

namespace SPLP.Simplex
noncomputable section

def resetFullSupport (k : ℕ) : Finset (Coord (k+1)) := Finset.univ.image (resetFamilyIndex k)
def psFullSupport (k : ℕ) : Finset (Coord (k+1)) := (resetPair k).image (resetFamilyIndex k)

theorem resetFullSupport_eq (k : ℕ) : resetFullSupport k=insert (newSIndex k) (firstFullSupport k) := by
  ext i
  constructor
  · intro hi
    obtain ⟨(_ | j),_,rfl⟩ := Finset.mem_image.mp hi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨some j,Finset.mem_univ _,rfl⟩

theorem psFullSupport_eq (k : ℕ) : psFullSupport k={newSIndex k,newPIndex k} := by
  simp only [psFullSupport,resetPair,Finset.image_insert,Finset.image_singleton]
  rfl

theorem newS_not_firstFullSupport (k : ℕ) : newSIndex k∉firstFullSupport k := by
  intro h
  obtain ⟨(_ | i),_,he⟩ := Finset.mem_image.mp h
  · simp [firstFamilyIndex,resetFamilyIndex,newSIndex] at he
  · exact padIndex_ne_last k _ 2 he

theorem nnlsColumns_comp_reset (k : ℕ) : nnlsColumns (k+1) ∘ resetFamilyIndex k=
    Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k) := by
  funext i
  simp only [nnlsColumns,Diagonal.columns,Function.comp_apply,resetFamily_eq]
  rfl

theorem reset_full_projection_iff (k : ℕ) (A : Finset (Option (Option (TerminalIndex k))))
    (W : Coord (k+1) → ℝ) :
    LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (A.image (resetFamilyIndex k)) W ↔
      LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k))
        Lift.target A (W ∘ resetFamilyIndex k) := by
  rw [Embedding.leastSquaresProjection_image_iff _ _ _ (resetFamilyIndex_injective k),nnlsColumns_comp_reset]

/-- Pulling back the actual inserted warm vector gives the printed reset
warm vector exactly. Only the entering s coefficient is overwritten. -/
theorem reset_insert_warm (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W) :
    (Function.update W (newSIndex k) 0) ∘ resetFamilyIndex k=printedResetWarm k := by
  funext i
  rcases i with _ | j
  · change Function.update W (newSIndex k) 0 (newSIndex k)=_
    rw [Function.update_self]
    simp only [printedResetWarm,Diagonal.weights,Projective.weights,resetWarmWeights_new_s,mul_zero,zero_div]
  · have hj : firstFamilyIndex k j∈firstFullSupport k := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have hne : firstFamilyIndex k j≠newSIndex k := fun h => newS_not_firstFullSupport k (h ▸ hj)
    change Function.update W (newSIndex k) 0 (firstFamilyIndex k j)=_
    rw [Function.update_of_ne hne,first_full_nnls_coefficients k W hW _ hj]
    unfold firstFullNNLSWeights canonicalNNLSWeights
    rw [first_full_point]
    change Lift.scale (firstPoint k)*firstFullRefWeights k (firstFamilyIndex k j)/nnlsWeight (k+1) (firstFamilyIndex k j)=_
    rw [firstFullRefWeights,Embedding.weights_apply _ (firstFamilyIndex_injective k)]
    simp only [printedResetWarm,Diagonal.weights,Projective.weights,resetWarmWeights_first]
    rfl

theorem reset_full_correction_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ} {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (resetFullSupport k) (Function.update W (newSIndex k) 0) B U path) :
    B=psFullSupport k ∧ weightedPoint (nnlsColumns (k+1)) B U=Lift.spanPoint (psPoint k) := by
  obtain ⟨b,oldpath,hB,hpath,hcorr⟩ := Embedding.correction_path_pullback (resetFamilyIndex k)
    (resetFamilyIndex_injective k) (reset_full_projection_iff k) run Finset.univ rfl
  rw [reset_insert_warm k W hW] at hcorr
  have hb := printed_reset_nnls_deletion k hcorr
  refine ⟨by rw [hB,hb];rfl,?_⟩
  rw [hB,Embedding.weightedPoint_image _ _ (resetFamilyIndex_injective k),nnlsColumns_comp_reset]
  exact reset_nnls_output_point k hcorr

theorem reset_full_correction_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W) :
    ∃ (U : Coord (k+1) → ℝ) (path : List (Finset (Coord (k+1)))),path.length=2 ∧
      CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
        (resetFullSupport k) (Function.update W (newSIndex k) 0) (psFullSupport k) U path := by
  obtain ⟨u,path,hlen,hcorr⟩ := printed_reset_nnls_exists k
  have h := Embedding.correction_path_image (resetFamilyIndex k) (resetFamilyIndex_injective k)
    (reset_full_projection_iff k) hcorr
  refine ⟨Embedding.weights (resetFamilyIndex k) u,path.map (fun A => A.image (resetFamilyIndex k)),
    by simpa using hlen,?_⟩
  apply h.warm_congr (Function.update W (newSIndex k) 0)
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  rw [Embedding.weights_apply _ (resetFamilyIndex_injective k)]
  exact congrFun (reset_insert_warm k W hW) j

end
end SPLP.Simplex
