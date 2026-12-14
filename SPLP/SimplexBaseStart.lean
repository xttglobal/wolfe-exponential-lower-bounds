/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLevelRuntime
import SPLP.NegativePairSymmetry

namespace SPLP.Simplex
noncomputable section

theorem wolfe_anchor_start_enters_base (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (wolfeVertices k none)=wolfeVertices k (some none) := by
  have h := Anchor.oracle_at_unique_gradient (anchorRadius_pos k) ho
    (Anchor.empty_projection (nnlsColumns k) Lift.target 0) none
    (nnls_zero_unique_entering k).1 (nnls_zero_unique_entering k).2
  simpa only [weightedPoint,Finset.sum_empty,zero_sub,wolfeVertices,Anchor.vertices] using h

theorem wolfe_base_anchor_negative (k : ℕ) :
    inner ℝ (wolfeVertices k (some none)) (wolfeVertices k none)<0 := by
  rw [real_inner_comm,wolfe_anchor_inner_nonanchor]
  linarith [anchorRadius_weight_gt_two k none]

theorem wolfe_anchor_prefix_first (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k none) N) (hN : 0<N) :
    run.corral 1={wolfeVertices k (some none),wolfeVertices k none} ∧
      run.point 1=NegativePair.point (wolfeVertices k (some none)) (wolfeVertices k none) ∧
      run.minorCount 0=1 := by
  have h := run.step 0 hN
  rw [run.initial_corral,run.initial] at h
  have hneg : inner ℝ (wolfeVertices k none) (wolfeVertices k (some none))<0 := by
    rw [real_inner_comm];exact wolfe_base_anchor_negative k
  obtain ⟨hC,hy,hn⟩ := negative_pair_major_unique (wolfe_anchor_start_enters_base k ho) hneg h
  exact ⟨hC.trans (Set.pair_comm _ _),hy.trans (NegativePair.point_comm hneg),hn⟩

theorem wolfe_base_prefix_first (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some none)) N) (hN : 0<N) :
    run.corral 1={wolfeVertices k (some none),wolfeVertices k none} ∧
      run.point 1=NegativePair.point (wolfeVertices k (some none)) (wolfeVertices k none) ∧
      run.minorCount 0=1 := by
  have h := run.step 0 hN
  rw [run.initial_corral,run.initial] at h
  exact negative_pair_major_unique (wolfe_base_start_enters_anchor k ho) (wolfe_base_anchor_negative k) h

theorem wolfe_base_one_cycle_exists (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (wolfeVertices k (some none)) 1) := by
  refine ⟨{
    point := fun m => if m=0 then wolfeVertices k (some none)
      else NegativePair.point (wolfeVertices k (some none)) (wolfeVertices k none)
    corral := fun m => if m=0 then {wolfeVertices k (some none)}
      else {wolfeVertices k (some none),wolfeVertices k none}
    minorCount := fun _ => 1
    initial := by simp
    initial_corral := by simp
    step := ?_ }⟩
  intro m hm
  have he : m=0 := by omega
  subst m
  simpa using wolfe_base_first_pair k ho

theorem wolfe_canonical_count_pos (k : ℕ) : 0<4*2^k-3 := by
  have h : 0<2^k := by positivity
  omega

theorem wolfe_base_count_exists (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfeRun o (wolfeVertices k (some none)) (4*2^k-3)) := by
  obtain ⟨canonical⟩ := wolfe_count_exists k ho
  obtain ⟨first⟩ := wolfe_base_one_cycle_exists k ho
  have hc := wolfe_anchor_prefix_first k ho canonical.toPrefix (wolfe_canonical_count_pos k)
  have hr := wolfe_base_prefix_first k ho first (by decide)
  obtain ⟨joined,_⟩ := first.splice_complete canonical (by decide)
    (wolfe_canonical_count_pos k) (hr.2.1.trans hc.2.1.symm) (hr.1.trans hc.1.symm)
  have he : 1+(4*2^k-3-1)=4*2^k-3 := by have h:=wolfe_canonical_count_pos k;omega
  rw [he] at joined
  exact ⟨joined⟩

theorem wolfe_base_prefix_splice (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some none)) N) (hN : 0<N) :
    ∃ joined : WolfePrefix o (wolfeVertices k none) (1+(N-1)),
      ∀ m,1≤m → m≤N → joined.point (1+(m-1))=run.point m ∧
        joined.corral (1+(m-1))=run.corral m := by
  obtain ⟨canonical⟩ := wolfe_count_exists k ho
  have hc := wolfe_anchor_prefix_first k ho canonical.toPrefix (wolfe_canonical_count_pos k)
  have hr := wolfe_base_prefix_first k ho run hN
  obtain ⟨joined,hs,_⟩ :=
    (canonical.toPrefix.truncate 1 (wolfe_canonical_count_pos k)).splice_after run
      (by decide) hN (hc.2.1.trans hr.2.1.symm) (hc.1.trans hr.1.symm)
  exact ⟨joined,hs⟩

theorem wolfe_base_execution_exact (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some none)) N) :
    N≤4*2^k-3 ∧
      ((‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N)) ↔ N=4*2^k-3) ∧
      (N<4*2^k-3 → ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n) := by
  by_cases hN : 0<N
  · obtain ⟨joined,hs⟩ := wolfe_base_prefix_splice k ho run hN
    obtain ⟨hbound,hstop,hnext⟩ := wolfe_execution_exact k ho joined
    have hy := (hs N hN le_rfl).1
    have hC := (hs N hN le_rfl).2
    rw [hy] at hstop
    refine ⟨by omega,hstop.trans (by omega),?_⟩
    intro hshort
    obtain ⟨C,y,n,hn⟩ := hnext (by omega)
    rw [hy,hC] at hn
    exact ⟨C,y,n,hn⟩
  · have he : N=0 := by omega
    subst N
    rw [run.initial,run.initial_corral]
    have hn := wolfe_base_first_pair k ho
    have hpos := wolfe_canonical_count_pos k
    exact ⟨by omega,by constructor;exact fun h => (not_le_of_gt hn.1 h).elim;omega,
      fun _ => ⟨_,_,_,hn⟩⟩

theorem wolfe_base_major_count (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k (some none)) N) : N=4*2^k-3 :=
  (wolfe_base_execution_exact k ho run.toPrefix).2.1.mp run.terminal

end
end SPLP.Simplex
