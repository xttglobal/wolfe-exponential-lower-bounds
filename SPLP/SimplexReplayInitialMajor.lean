/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayTrace

namespace SPLP.Simplex
noncomputable section

theorem replayFullWarm_projection (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) :
    LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (replayFullSupport k A) (replayFullWarm k A a) := by
  rw [replayFullSupport,Embedding.leastSquaresProjection_image_iff _ _ _ (replayFamilyIndex_injective k),
    nnlsColumns_comp_replay,replayFullWarm,Embedding.weights_comp _ (replayFamilyIndex_injective k)]
  have h := Diagonal.projection_scaled (replayNNLSWeight_pos k)
    (Lift.projection_lifts_on (replayFamily k) (replay_projection k A a ha))
  rwa [replay_weights_point] at h

theorem replayFullWarm_positive (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (ha : ∀ i∈A,0<a i) :
    ∀ i∈replayFullSupport k A,0<replayFullWarm k A a i := by
  have hp := (PairExtension.positive_iff A a
    (replayScale_bounds k (affine_weights_norm_pos k A a hs))).mpr ha
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  rw [replayFullWarm,Embedding.weights_apply _ (replayFamilyIndex_injective k)]
  exact div_pos (mul_pos (Lift.scale_pos _) (hp j hj)) (replayNNLSWeight_pos k j)

/-- A positive replay projection forces immediate acceptance, for every
actual warm vector and every permitted correction choice. -/
theorem replay_full_positive_correction_unique (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) (hp : ∀ i∈A,0<a i)
    {B : Finset (Coord (k+1))} {w W : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (replayFullSupport k A) w B W path) :
    B=replayFullSupport k A ∧ path=[replayFullSupport k A] ∧
      ∀ i∈replayFullSupport k A,W i=replayFullWarm k A a i := by
  cases run with
  | accept hW _ => exact ⟨rfl,rfl,replayFullWarm_coefficients k A a ha W hW⟩
  | delete hZ hbad _ _ _ =>
    obtain ⟨i,hi,hzi⟩ := hbad
    rw [replayFullWarm_coefficients k A a ha _ hZ i hi] at hzi
    exact (not_lt_of_ge hzi (replayFullWarm_positive k A a ha.1 hp i hi)).elim

theorem replay_empty_support_corral (k : ℕ) :
    IsCorralAt (maintainedSet (vertices (k+1)) (replayFullSupport k ∅)) (lastPoint k) := by
  have he : maintainedSet (vertices (k+1)) (replayFullSupport k ∅)=
      maintainedSet (lastFamily k) lastPair := by
    rw [replayFullSupport,Embedding.maintainedSet_image,← replayFamily_eq,replay_support_set,lastPair_set]
    simp only [maintainedSet,Finset.coe_empty,Set.image_empty]
    ext x
    simp only [Set.mem_insert_iff,Set.mem_empty_iff_false,Set.mem_singleton_iff]
    tauto
  rw [he]
  exact last_pair_corral k

/-- The pair state is derived from its actual least-squares projection,
without assuming prescribed stored coefficients. -/
theorem replay_pair_nnls_point (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W) :
    weightedPoint (nnlsColumns (k+1)) (replayFullSupport k ∅) W=Lift.spanPoint (lastPoint k) := by
  obtain ⟨a,_,_,he,ha,_⟩ := (replay_empty_support_corral k).reindex
    (vertices_linearIndependent (k+1)).affineIndependent.injective
  have h := Lift.weighted_projection_point_on (vertices (k+1)) (replayFullSupport k ∅) a ha
    (nnlsWeight (k+1)) (nnlsWeight_pos (k+1)) W hW
  rwa [he] at h

theorem replay_pair_nnls_gradient (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W)
    (i : Coord (k+1)) :
    nnlsGradient (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W i=
      nnlsPrice (k+1) (lastPoint k) i := by
  unfold nnlsGradient
  rw [replay_pair_nnls_point k W hW]
  rfl

/-- The first actual major update from the completed r/s pair is forced:
it inserts the old base and accepts one strictly positive projection. -/
theorem replay_pair_major_unique (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W)
    {B : Finset (Coord (k+1))} {U : Coord (k+1) → ℝ}
    {path : List (Finset (Coord (k+1)))}
    (run : NNLSMajorStep (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W B U path) :
    B=replayFullSupport k {none} ∧ path=[replayFullSupport k {none}] ∧
      ∀ i∈replayFullSupport k {none},U i=replayFullWarm k {none} (replayInitialWeights k) i := by
  obtain ⟨i,_,_,hmin,hcorr⟩ := run
  have hi : i=none := by
    by_contra hn
    have h := hmin none
    rw [replay_pair_nnls_gradient k W hW,replay_pair_nnls_gradient k W hW] at h
    exact (not_lt_of_ge h) ((replay_initial_unique_entering k).2 i hn)
  subst i
  have hs : insert (none : Coord (k+1)) (replayFullSupport k ∅)=replayFullSupport k {none} :=
    (replayFullSupport_insert k ∅ none).symm
  rw [hs] at hcorr
  apply replay_full_positive_correction_unique k {none} (replayInitialWeights k)
    (replayInitialWeights_projection k) _ hcorr
  intro i hi
  have he : i=none := Finset.mem_singleton.mp hi
  subst i
  simp [replayInitialWeights]

/-- Existence of that actual update holds for any completed pair output,
so the preceding last-transition coefficients can be used unchanged. -/
theorem replay_pair_major_exists (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W) :
    NNLSMajorStep (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W
      (replayFullSupport k {none}) (replayFullWarm k {none} (replayInitialWeights k))
      [replayFullSupport k {none}] := by
  refine ⟨none,?_,?_,?_,?_⟩
  · exact fun h => (Finset.notMem_empty none) ((pad_mem_replayFullSupport k ∅ none).mp h)
  · rw [replay_pair_nnls_gradient k W hW]
    exact (replay_initial_unique_entering k).1
  · intro i
    rw [replay_pair_nnls_gradient k W hW,replay_pair_nnls_gradient k W hW]
    by_cases hi : i=none
    · subst i;exact le_rfl
    · exact ((replay_initial_unique_entering k).2 i hi).le
  · have hs : insert (none : Coord (k+1)) (replayFullSupport k ∅)=replayFullSupport k {none} :=
      (replayFullSupport_insert k ∅ none).symm
    rw [hs]
    apply CorrectionPath.accept (replayFullWarm_projection k {none} (replayInitialWeights k)
      (replayInitialWeights_projection k))
    apply replayFullWarm_positive k {none} (replayInitialWeights k) (replayInitialWeights_sum k)
    intro i hi
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    simp [replayInitialWeights]

end
end SPLP.Simplex
