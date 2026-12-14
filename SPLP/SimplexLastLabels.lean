/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetMajor

namespace SPLP.Simplex
noncomputable section

def lastFamilyIndex (k : ℕ) (i : Fin 3) : Coord (k+1) := some (Fin.last k,i)

theorem lastFamilyIndex_injective (k : ℕ) : Function.Injective (lastFamilyIndex k) := by
  intro i j h
  simpa only [lastFamilyIndex,Option.some.injEq,Prod.mk.injEq,true_and] using h

def lastFullSupport (k : ℕ) : Finset (Coord (k+1)) := Finset.univ.image (lastFamilyIndex k)

theorem lastFullSupport_eq (k : ℕ) : lastFullSupport k=insert (newRIndex k) (psFullSupport k) := by
  rw [psFullSupport_eq]
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    fin_cases j <;> simp [lastFamilyIndex,newRIndex,newPIndex,newSIndex]
  · intro hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩

theorem lastPair_image (k : ℕ) : (lastPair.image (lastFamilyIndex k))=replayFullSupport k ∅ := by
  rw [replayFullSupport_eq]
  simp only [lastPair,Finset.image_insert,Finset.image_singleton,Finset.image_empty,Finset.insert_empty]
  change {newRIndex k,newSIndex k}={newSIndex k,newRIndex k}
  exact Finset.pair_comm _ _

theorem newR_not_psFullSupport (k : ℕ) : newRIndex k∉psFullSupport k := by
  rw [psFullSupport_eq]
  simp [newRIndex,newSIndex,newPIndex]

theorem nnlsColumns_comp_last (k : ℕ) : nnlsColumns (k+1) ∘ lastFamilyIndex k=
    Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k) := rfl

theorem last_full_projection_iff (k : ℕ) (A : Finset (Fin 3)) (W : Coord (k+1) → ℝ) :
    LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (A.image (lastFamilyIndex k)) W ↔
      LeastSquaresProjectionOn (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k))
        Lift.target A (W ∘ lastFamilyIndex k) := by
  rw [Embedding.leastSquaresProjection_image_iff _ _ _ (lastFamilyIndex_injective k),nnlsColumns_comp_last]

/-- The actual last-transition warm vector preserves the actual p/s
output coefficients and sets only the entering r coefficient to zero. -/
theorem last_insert_warm (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W) :
    (Function.update W (newRIndex k) 0) ∘ lastFamilyIndex k=printedLastWarm k := by
  have hp := ps_full_nnls_coefficients k W hW (some none) (by simp [resetPair])
  have hs := ps_full_nnls_coefficients k W hW none (by simp [resetPair])
  funext i
  fin_cases i
  · change Function.update W (newRIndex k) 0 (newPIndex k)=_
    rw [Function.update_of_ne (by simp [newPIndex,newRIndex])]
    change W (resetFamilyIndex k (some none))=_
    rw [hp]
    simp [printedLastWarm,Diagonal.weights,Projective.weights,lastWarmWeights,lastNNLSWeight,
      resetNNLSWeight,resetFamilyIndex,resetPairWeights,nnlsWeight]
  · change Function.update W (newRIndex k) 0 (newRIndex k)=_
    rw [Function.update_self]
    simp [printedLastWarm,Diagonal.weights,Projective.weights,lastWarmWeights]
  · change Function.update W (newRIndex k) 0 (newSIndex k)=_
    rw [Function.update_of_ne (by simp [newSIndex,newRIndex])]
    change W (resetFamilyIndex k none)=_
    rw [hs]
    simp [printedLastWarm,Diagonal.weights,Projective.weights,lastWarmWeights,lastNNLSWeight,
      resetNNLSWeight,resetFamilyIndex,resetPairWeights,nnlsWeight]

theorem last_full_correction_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ} {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (lastFullSupport k) (Function.update W (newRIndex k) 0) B U path) :
    B=replayFullSupport k ∅ ∧ path.length=2 ∧
      weightedPoint (nnlsColumns (k+1)) B U=Lift.spanPoint (lastPoint k) := by
  obtain ⟨b,oldpath,hB,hpath,hcorr⟩ := Embedding.correction_path_pullback (lastFamilyIndex k)
    (lastFamilyIndex_injective k) (last_full_projection_iff k) run Finset.univ rfl
  rw [last_insert_warm k W hW] at hcorr
  obtain ⟨hb,hlen⟩ := last_nnls_correction_unique k hcorr
  refine ⟨by rw [hB,hb,lastPair_image],by rw [hpath,List.length_map];exact hlen,?_⟩
  rw [hB,Embedding.weightedPoint_image _ _ (lastFamilyIndex_injective k),nnlsColumns_comp_last]
  exact last_nnls_output_point k hcorr

theorem last_full_correction_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (psFullSupport k) W) :
    ∃ (U : Coord (k+1) → ℝ) (path : List (Finset (Coord (k+1)))),path.length=2 ∧
      CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
        (lastFullSupport k) (Function.update W (newRIndex k) 0) (replayFullSupport k ∅) U path := by
  obtain ⟨u,path,hlen,hcorr⟩ := last_nnls_correction_exists k
  have h := Embedding.correction_path_image (lastFamilyIndex k) (lastFamilyIndex_injective k)
    (last_full_projection_iff k) hcorr
  rw [lastPair_image] at h
  refine ⟨Embedding.weights (lastFamilyIndex k) u,path.map (fun A => A.image (lastFamilyIndex k)),
    by simpa using hlen,?_⟩
  apply h.warm_congr (Function.update W (newRIndex k) 0)
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  rw [Embedding.weights_apply _ (lastFamilyIndex_injective k)]
  exact congrFun (last_insert_warm k W hW) j

end
end SPLP.Simplex
