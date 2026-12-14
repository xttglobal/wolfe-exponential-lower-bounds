/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayEmbedding
import SPLP.EmbeddingUpdates
import SPLP.NNLSCanonical
import SPLP.NNLSMajorCongruence

namespace SPLP.Simplex
noncomputable section

theorem replayFullSupport_insert (k : ℕ) (A : Finset (Coord k)) (i : Coord k) :
    replayFullSupport k (insert i A)=insert (padIndex k i) (replayFullSupport k A) := by
  rw [replayFullSupport_eq,replayFullSupport_eq,Finset.image_insert]
  ext j
  simp only [Finset.mem_insert]
  tauto

theorem pad_mem_replayFullSupport (k : ℕ) (A : Finset (Coord k)) (i : Coord k) :
    padIndex k i∈replayFullSupport k A ↔ i∈A := by
  rw [replayFullSupport_eq]
  simp only [Finset.mem_insert,newSIndex,newRIndex,padIndex_ne_last,false_or]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact (padIndex_injective k he) ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem replayNNLSWarm_insert (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (i : Coord k) (hi : i∉A) :
    replayNNLSWarm k (insert i A) (Function.update w i 0)=
      Function.update (replayNNLSWarm k A w) (some (some i)) 0 := by
  unfold replayNNLSWarm
  rw [nnls_insert_warm_point (vertices k) A w i hi]
  funext j
  rcases j with _ | (_ | j)
  · simp [Diagonal.weights,Projective.weights,PairExtension.weights]
  · simp [Diagonal.weights,Projective.weights,PairExtension.weights]
  · by_cases hj : j=i
    · subst j
      simp [Diagonal.weights,Projective.weights,PairExtension.weights]
    · simp [Diagonal.weights,Projective.weights,PairExtension.weights,hj]

/-- Exact equality of the actual inserted warm vectors, including all
normalization and printed diagonal weights. -/
theorem replayFullWarm_insert (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (i : Coord k) (hi : i∉A) :
    replayFullWarm k (insert i A) (Function.update w i 0)=
      Function.update (replayFullWarm k A w) (padIndex k i) 0 := by
  unfold replayFullWarm
  rw [replayNNLSWarm_insert k A w i hi,Embedding.weights_update_zero _ (replayFamilyIndex_injective k)]
  rfl

theorem replayFullWarm_gradient (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (i : Coord (k+1)) :
    nnlsGradient (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) (replayFullWarm k A w) i=
      nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) i := by
  unfold nnlsGradient
  rw [replayFullWarm_point k A w hs]
  rfl

theorem canonical_old_gradient (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (i : Coord k) :
    nnlsGradient (nnlsColumns k) Lift.target A (canonicalNNLSWeights (vertices k) (nnlsWeight k) A w) i=
      nnlsPrice k (weightedPoint (vertices k) A w) i := by
  unfold nnlsGradient nnlsColumns
  rw [canonicalNNLSWeights_point _ _ (nnlsWeight_pos k) A w hs]
  rfl

/-- All actual output coefficients on a replay support equal the canonical
next warm state, independently of values outside the maintained support. -/
theorem replayFullWarm_coefficients (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) W) :
    ∀ i∈replayFullSupport k A,W i=replayFullWarm k A w i := by
  have hp := (Embedding.leastSquaresProjection_image_iff _ _ _ (replayFamilyIndex_injective k)
    (PairExtension.support A) W).mp hW
  rw [nnlsColumns_comp_replay] at hp
  have hc := Lift.weighted_projection_coefficients_on (replayFamily k) (replayFamily_affineIndependent k)
    (PairExtension.support A) (PairExtension.weights (replayScale k (weightedPoint (vertices k) A w)) w)
    (replay_projection k A w hw) (replayNNLSWeight k) (replayNNLSWeight_pos k) (W ∘ replayFamilyIndex k) hp
  rw [replay_weights_point] at hc
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  rw [replayFullWarm,Embedding.weights_apply _ (replayFamilyIndex_injective k)]
  exact hc j hj

/-- Minimum-gradient choices transfer even if the old minimum has ties. -/
theorem replay_min_entering (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (hw : ∀ i∈A,0≤w i) (i : Coord k)
    (hneg : nnlsPrice k (weightedPoint (vertices k) A w) i<0)
    (hmin : ∀ j : Coord k,nnlsPrice k (weightedPoint (vertices k) A w) i≤
      nnlsPrice k (weightedPoint (vertices k) A w) j) :
    nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) (padIndex k i)<0 ∧
    ∀ j : Coord (k+1),nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) (padIndex k i)≤
      nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) j := by
  let z := weightedPoint (vertices k) A w
  have hf := replayPriceFactor_pos k (affine_weights_norm_pos k A w hs)
  have hn : nnlsPrice (k+1) (replayPoint k z) (padIndex k i)<0 := by
    rw [replay_nnlsPrice_old]
    exact mul_neg_of_pos_of_neg hf hneg
  refine ⟨hn,?_⟩
  intro j
  rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
  · rw [replay_nnlsPrice_old,replay_nnlsPrice_old]
    exact mul_le_mul_of_nonneg_left (hmin l) hf.le
  · exact hn.le.trans (nnlsPrice_nonneg _ _ _ (replay_p_excess_pos k A w hs hw).le)
  · exact hn.le.trans (nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k z false).ge)
  · exact hn.le.trans (nnlsPrice_nonneg _ _ _ (replay_pair_excess_zero k z true).ge)

end
end SPLP.Simplex
