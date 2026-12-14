/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayNNLS

namespace SPLP.Simplex
noncomputable section

theorem replay_corral (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) (hp : ∀ i∈A,0<w i) :
    IsCorralAt (maintainedSet (replayFamily k) (PairExtension.support A))
      (replayPoint k (weightedPoint (vertices k) A w)) := by
  have hproj := replay_projection k A w hw
  have hρ := replayScale_bounds k (affine_weights_norm_pos k A w hw.1)
  have hn := affine_minimum_inner _ (weightedPoint_mem_affineSpan hproj.1) hproj.2
  have hc := corral_on_of_positive_stationarity (replayFamily k) (replayFamily_affineIndependent k)
    (PairExtension.support A) _ hproj.1 ((PairExtension.positive_iff A w hρ).mpr hp) _
    (fun i hi => hn _ (subset_affineSpan ℝ _ ⟨i,hi,rfl⟩))
  rwa [replay_weights_point] at hc

/-- Every old completed corral gives an actual completed corral after
adjoining the pair, with the displayed transformed minimum. -/
theorem replay_corral_of_corral (k : ℕ) (A : Finset (Coord k)) (z : Space k)
    (hc : IsCorralAt (maintainedSet (vertices k) A) z) :
    IsCorralAt (maintainedSet (replayFamily k) (PairExtension.support A)) (replayPoint k z) := by
  obtain ⟨w,hp,_,he,hproj,_⟩ := hc.reindex (vertices_linearIndependent k).affineIndependent.injective
  have h := replay_corral k A w hproj hp
  rwa [he] at h

theorem replay_support_set (k : ℕ) (A : Finset (Coord k)) :
    maintainedSet (replayFamily k) (PairExtension.support A)=
      insert (s (Fin.last k)) (insert (r (Fin.last k)) (pad k '' maintainedSet (vertices k) A)) := by
  ext x
  constructor
  · rintro ⟨(_ | (_ | i)),hi,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨vertices k i,⟨i,(PairExtension.old_mem A i).mp hi,rfl⟩,rfl⟩)
  · rintro (rfl | rfl | ⟨x,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨none,PairExtension.none_mem A,rfl⟩
    · exact ⟨some none,PairExtension.pair_mem A,rfl⟩
    · exact ⟨some (some i),(PairExtension.old_mem A i).mpr hi,rfl⟩

theorem pad_terminal_mem_iff (k : ℕ) (i : Coord k) :
    padIndex k i∈terminalIndices (k+1) ↔ i∈terminalIndices k := by
  rcases i with _ | ⟨j,t⟩ <;> simp [terminalIndices,padIndex]

/-- The terminal support under replay is exactly O_(k+1), not merely a
subset of it. -/
theorem terminalSet_succ (k : ℕ) :
    terminalSet (k+1)=insert (s (Fin.last k)) (insert (r (Fin.last k)) (pad k '' terminalSet k)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨i,hi,rfl⟩
    rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | rfl | rfl
    · right;right
      exact ⟨vertices k j,⟨j,(pad_terminal_mem_iff k j).mp hi,rfl⟩,pad_vertices k j⟩
    · simp [terminalIndices,newPIndex] at hi
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro x (rfl | rfl | ⟨x,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨newSIndex k,by simp [terminalIndices,newSIndex],rfl⟩
    · exact ⟨newRIndex k,by simp [terminalIndices,newRIndex],rfl⟩
    · exact ⟨padIndex k i,(pad_terminal_mem_iff k i).mpr hi,(pad_vertices k i).symm⟩

theorem replay_terminal_support (k : ℕ) :
    maintainedSet (replayFamily k) (PairExtension.support (terminalIndices k))=terminalSet (k+1) := by
  rw [replay_support_set,terminalSet_succ]
  rfl

/-- At the end of replay, its physical reference point is the full
next-level optimum certified independently of the algorithm. -/
theorem replay_terminal_point (k : ℕ) : replayPoint k (optimum k)=optimum (k+1) := by
  have hc := replay_corral_of_corral k (terminalIndices k) (optimum k) (terminalSet_corral k)
  rw [replay_terminal_support] at hc
  obtain ⟨ι,hι,p,w,hr,_,_,_,_,hm,hn,_⟩ := hc
  obtain ⟨κ,hκ,q,u,hq,_,_,_,_,hm',_,hu⟩ := terminalSet_corral (k+1)
  exact hu _ hm (hn _ hm')

end
end SPLP.Simplex
