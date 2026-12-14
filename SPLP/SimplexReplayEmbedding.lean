/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionEmbedding
import SPLP.SimplexReplayCorrals
import SPLP.SimplexNNLSInitialization

namespace SPLP.Simplex
noncomputable section

/-- Replay supports in the actual full input's labels. -/
def replayFullSupport (k : ℕ) (A : Finset (Coord k)) : Finset (Coord (k+1)) :=
  (PairExtension.support A).image (replayFamilyIndex k)

def replayFullWarm (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ) : Coord (k+1) → ℝ :=
  Embedding.weights (replayFamilyIndex k) (replayNNLSWarm k A w)

theorem nnlsColumns_comp_replay (k : ℕ) : nnlsColumns (k+1) ∘ replayFamilyIndex k=
    Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k) := by
  funext i
  simp only [nnlsColumns,Diagonal.columns,replayNNLSWeight,Function.comp_apply,replayFamily_eq]

theorem replayFullSupport_eq (k : ℕ) (A : Finset (Coord k)) :
    replayFullSupport k A=insert (newSIndex k) (insert (newRIndex k) (A.image (padIndex k))) := by
  simp only [replayFullSupport,PairExtension.support,Finset.image_insert,Finset.image_image,
    Function.comp_def,replayFamilyIndex]

theorem replayFullWarm_point (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) :
    weightedPoint (nnlsColumns (k+1)) (replayFullSupport k A) (replayFullWarm k A w)=
      Lift.spanPoint (replayPoint k (weightedPoint (vertices k) A w)) := by
  rw [replayFullSupport,replayFullWarm,Embedding.weightedPoint_image _ _ (replayFamilyIndex_injective k),
    Embedding.weights_comp _ (replayFamilyIndex_injective k),nnlsColumns_comp_replay]
  exact replayNNLSWarm_point k A w hs

/-- The complete replay correspondence now uses the full input's actual
labels and columns at every minor projection. -/
theorem replay_nnls_full_paths_iff (k : ℕ) (A B : Finset (Coord k))
    (w : Coord k → ℝ) (path : List (Finset (Coord k))) (hs : ∑ i∈A,w i=1) :
    (∃ u,CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target)
      A (Diagonal.weights (nnlsWeight k) (Projective.weights (Lift.scale (weightedPoint (vertices k) A w)) w))
      B u path) ↔
    ∃ U,CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (replayFullSupport k A) (replayFullWarm k A w) (replayFullSupport k B) U
      (path.map (replayFullSupport k)) := by
  have he (C : Finset (Option (Option (Coord k)))) (W : Coord (k+1) → ℝ) :
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (C.image (replayFamilyIndex k)) W ↔
        LeastSquaresProjectionOn
          (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target C (W ∘ replayFamilyIndex k) := by
    rw [Embedding.leastSquaresProjection_image_iff _ _ _ (replayFamilyIndex_injective k),nnlsColumns_comp_replay]
  have emb := Embedding.correction_support_paths_image_iff (replayFamilyIndex k)
    (replayFamilyIndex_injective k) he (PairExtension.support A) (PairExtension.support B)
    (replayNNLSWarm k A w) (path.map PairExtension.support)
  have mid := replay_nnls_support_paths_iff k A B w path hs
  convert mid.trans emb using 1 <;>
    simp only [nnlsColumns,List.map_map,Function.comp_def,replayFullSupport,replayFullWarm]
  rfl

/-- Physical output identification for any actual full-input projection
whose support is an old support together with the new pair. -/
theorem replay_full_projection_point (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) W) :
    weightedPoint (nnlsColumns (k+1)) (replayFullSupport k A) W=
      Lift.spanPoint (replayPoint k (weightedPoint (vertices k) A w)) := by
  have hp := (Embedding.leastSquaresProjection_image_iff _ _ _ (replayFamilyIndex_injective k)
    (PairExtension.support A) W).mp hW
  rw [nnlsColumns_comp_replay] at hp
  rw [replayFullSupport,Embedding.weightedPoint_image _ _ (replayFamilyIndex_injective k),nnlsColumns_comp_replay]
  exact replay_nnls_projection_point k A w hw (W ∘ replayFamilyIndex k) hp

end
end SPLP.Simplex
