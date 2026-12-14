/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPairTheorem

namespace SPLP
noncomputable section

theorem nnlsSlice_at_split {α : Type} (f : ℕ → α) (s n : ℕ) (before after : List α) (x : α)
    (he : nnlsSlice f s n=before++x::after) : f (s+before.length)=x := by
  induction before generalizing s n with
  | nil =>
    cases n with
    | zero => simp [nnlsSlice] at he
    | succ n => exact (List.cons.inj he).1
  | cons y before ih =>
    cases n with
    | zero => simp [nnlsSlice] at he
    | succ n =>
      have ht := (List.cons.inj he).2
      have h := ih (s+1) n ht
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

namespace Simplex

def canonicalPairTime (j : ℕ) : ℕ := 4*2^j

theorem canonicalPairTime_pos (j : ℕ) : 0<canonicalPairTime j := by unfold canonicalPairTime;positivity

/-- Exact location of each isolated r/s pair in the printed completed
support list, before the replay of its preceding levels. -/
theorem nnlsSupportList_pair_position (k : ℕ) (j : Fin k) :
    ∃ before after,nnlsSupportList k=before++startPairIndices k j::after ∧
      before.length+1=canonicalPairTime j.val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine ⟨(nnlsSupportList k).map (prefixFullSupport k)++[firstFullSupport k,psFullSupport k],
        (nnlsSupportList k).map (replayFullSupport k),?_,?_⟩
      · simp only [nnlsSupportList,startPairIndices_last,List.append_assoc,List.cons_append,List.nil_append]
      · simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil,Fin.val_last,
          canonicalPairTime] using nnlsSupportList_length_add_three k
    · obtain ⟨before,after,he,hlen⟩ := ih j
      refine ⟨before.map (prefixFullSupport k),
        after.map (prefixFullSupport k)++[firstFullSupport k,psFullSupport k,replayFullSupport k ∅]++
          (nnlsSupportList k).map (replayFullSupport k),?_,by simpa using hlen⟩
      rw [nnlsSupportList,he,List.map_append,List.map_cons,prefix_startPairIndices]
      simp only [List.append_assoc,List.cons_append]

theorem canonicalPairTime_le_count (k : ℕ) (j : Fin k) : canonicalPairTime j.val≤4*2^k-3 := by
  obtain ⟨before,after,he,hlen⟩ := nnlsSupportList_pair_position k j
  have h := nnlsSupportList_length_add_three k
  rw [he,List.length_append,List.length_cons] at h
  omega

theorem nnls_run_at_pair (k : ℕ) (j : Fin k) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    run.support (canonicalPairTime j.val)=startPairIndices k j := by
  obtain ⟨before,after,he,hlen⟩ := nnlsSupportList_pair_position k j
  have hs := nnlsSlice_at_split run.support 1 N before after (startPairIndices k j)
    ((nnls_run_supports_exact k run).trans he)
  simpa only [Nat.add_comm 1,hlen] using hs

/-- The list position gives the actual anchored point as well as its
corral; the least-squares certificate determines the point uniquely. -/
theorem wolfe_run_at_pair (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k none) N) :
    run.corral (canonicalPairTime j.val)={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point (canonicalPairTime j.val)=startPairAnchorPoint k j := by
  have hm : canonicalPairTime j.val≤N := by rw [wolfe_major_count k ho run];exact canonicalPairTime_le_count k j
  obtain ⟨nnls,hpoint,hcorral,_⟩ := anchor_run_pullback k ho run
  have hS := nnls_run_at_pair k j nnls
  have hp := (Anchor.nnls_completed nnls (canonicalPairTime j.val) hm).1
  rw [hS] at hp
  refine ⟨?_,?_⟩
  · rw [hcorral _ hm,hS,startPairAnchor_set]
  · rw [hpoint _ hm,hS,start_pair_nnls_output_point k j _ hp,Lift.spanPoint_sub_target]
    rfl

end Simplex
end
end SPLP
