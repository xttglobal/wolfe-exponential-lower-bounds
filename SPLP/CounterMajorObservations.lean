/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRunObservations

namespace SPLP.Counter
noncomputable section

theorem major_observation_reindexed {b m n : ℕ} (hm : m < 2^b)
    {C' : Set (EuclideanSpace ℝ (Fin (b+1)))} {y' : EuclideanSpace ℝ (Fin (b+1))} {x : ℝ}
    (h : MajorObservation (boxOracle 3 b) (corralSet 3 b m) (closedPoint 3 b m) C' y' n x) :
    ∃ A u, MinorObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n x := by
  obtain ⟨_,ι,hι,hd,p,w,A,u,hr,hp,_,hs,hy,_,_,hobs,_,_⟩ := h
  have hr' : Set.range p = Set.range (enlargedVertices 3 b m) := by
    rw [hr,closedPoint_oracle (c := 3) (by norm_num) hm,enlarged_range 3 hm]
  obtain ⟨e,he,hw⟩ := barycentric_reindex_unique hp
    (enlarged_affineIndependent (c := 3) (by norm_num) hm) hr' hs (warmWeights_sum 3 hm)
    (hy.trans (warmWeights_combination (c := 3) (by norm_num) hm).symm)
  have hpq : p ∘ e.symm = enlargedVertices 3 b m := by
    funext j
    simpa using (he (e.symm j)).symm
  have hwq : w ∘ e.symm = warmWeights 3 b m := by
    funext j
    simpa using hw (e.symm j)
  have hmap : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := by simp
  have ho := hobs.reindex e
  rw [hpq,hwq,hmap] at ho
  exact ⟨_,_,ho⟩

theorem canonical_minor_major_observation {b m n : ℕ} (hm : m < 2^b)
    {A : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ}
    {C' : Set (EuclideanSpace ℝ (Fin (b+1)))} {y' : EuclideanSpace ℝ (Fin (b+1))} {x : ℝ}
    (hobs : MinorObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n x)
    (hC : maintainedSet (enlargedVertices 3 b m) A = C')
    (hy : weightedPoint (enlargedVertices 3 b m) A u = y') :
    MajorObservation (boxOracle 3 b) (corralSet 3 b m) (closedPoint 3 b m) C' y' n x := by
  refine ⟨closedPoint_improving (by norm_num) hm,CycleIndex b m,inferInstance,inferInstance,
    enlargedVertices 3 b m,warmWeights 3 b m,A,u,?_,enlarged_affineIndependent (by norm_num) hm,
    warmWeights_nonneg (by norm_num) hm,warmWeights_sum 3 hm,warmWeights_combination (by norm_num) hm,
    ?_,?_,hobs,hC,hy⟩
  · rw [closedPoint_oracle (c := 3) (by norm_num) hm]
    exact enlarged_range 3 hm
  · intro i hi
    have heq : i = none := (enlarged_affineIndependent (c := 3) (by norm_num) hm).injective (by
      simpa only [closedPoint_oracle (c := 3) (by norm_num) hm,enlargedVertices,Option.elim_none] using hi)
    subst i
    rfl
  · intro i hi
    cases i with
    | none => exact (hi (closedPoint_oracle (c := 3) (by norm_num) hm).symm).elim
    | some j => exact activeWeights_pos (by norm_num) hm j

theorem major_observation8_bound {m n : ℕ} (hm : m < 2^7)
    {C' : Set (EuclideanSpace ℝ (Fin 8))} {y' : EuclideanSpace ℝ (Fin 8)} {x : ℝ}
    (h : MajorObservation (boxOracle 3 7) (corralSet 3 7 m) (closedPoint 3 7 m) C' y' n x) :
    ScalarBitBound 105 x := by
  obtain ⟨A,u,ho⟩ := major_observation_reindexed hm h
  exact minor_observations8 hm ho

theorem major_observation12_bound {m n : ℕ} (hm : m < 2^11)
    {C' : Set (EuclideanSpace ℝ (Fin 12))} {y' : EuclideanSpace ℝ (Fin 12)} {x : ℝ}
    (h : MajorObservation (boxOracle 3 11) (corralSet 3 11 m) (closedPoint 3 11 m) C' y' n x) :
    ScalarBitBound 241 x := by
  obtain ⟨A,u,ho⟩ := major_observation_reindexed hm h
  exact minor_observations12 hm ho

end
end SPLP.Counter
