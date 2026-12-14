/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSAnchorMajor

namespace SPLP.Simplex
noncomputable section

/-- The strict branch selection applies to the actual first completed
iterate of every p-start prefix, not merely to a named projection formula. -/
theorem wolfe_p_prefix_second_entering (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 0<N) :
    o (run.point 1)=wolfeVertices k (startPSChoice k j) ∧
      inner ℝ (o (run.point 1)) (run.point 1)<‖run.point 1‖^2 := by
  rw [(wolfe_level_prefix_first k j 0 ho run hN).2.1]
  exact wolfe_p_start_second_entering k j ho

theorem wolfe_p_later_two_cycle_exists (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j 0) 2) := by
  refine ⟨{
    point := fun m => if m=0 then startVertex k j 0 else if m=1 then firstPairPoint k j 0 else startPSAnchorPoint k j
    corral := fun m => if m=0 then {startVertex k j 0} else if m=1 then {startVertex k j 0,startVertex k j 2}
      else {wolfeVertices k none,startVertex k j 0,startVertex k j 2}
    minorCount := fun _ => 1
    initial := by simp
    initial_corral := by simp
    step := ?_ }⟩
  intro m hm
  interval_cases m
  · simpa only [Nat.reduceAdd,ite_true,ite_false,show ¬(1:ℕ)=0 by decide,show (1:ℕ)=1 from rfl,
      show (0:ℕ)=0 from rfl,show startPartner 0=2 from rfl] using wolfe_first_pair_exists k j 0 ho
  · simpa using wolfe_ps_anchor_exists k j hj ho

theorem wolfe_p_later_prefix_two (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 2≤N) :
    run.corral 2={wolfeVertices k none,startVertex k j 0,startVertex k j 2} ∧
      run.point 2=startPSAnchorPoint k j ∧ run.minorCount 0=1 ∧ run.minorCount 1=1 := by
  obtain ⟨hC,hy,hn⟩ := wolfe_level_prefix_first k j 0 ho run (by omega)
  have h := run.step 1 (by omega)
  rw [hC,hy] at h
  obtain ⟨hC₂,hy₂,hn₂⟩ := wolfe_ps_anchor_unique k j hj ho h
  exact ⟨hC₂,hy₂,hn,hn₂⟩

/-- Anchor retention begins at the acquired p/s state; no anchor-start
initialization or eventual-termination hypothesis is used. -/
theorem wolfe_p_later_anchor_retained (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (m : ℕ) (hm₂ : 2≤m) (hm : m≤N) :
    wolfeVertices k none ∈ run.corral m := by
  obtain ⟨hC,hy,_,_⟩ := wolfe_p_later_prefix_two k j hj ho run (by omega)
  rw [← startPSAnchor_set] at hC
  have hy' : run.point 2=weightedPoint (nnlsColumns k) (startPSIndices k j) (startPSNNLSWeights k j)-Lift.target := by
    rw [hy,startPSNNLSWeights_point,Lift.spanPoint_sub_target]
    rfl
  obtain ⟨B,u,_,_,hB,_⟩ := Anchor.prefix_state_from (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k)
    (anchorRadius_eq k) (anchor_projection_bound k) ho run (startPSNNLSWeights_projection k j)
    (fun i _ => startPSNNLSWeights_pos k j i) hC hy' m hm₂ hm
  rw [hB]
  exact ⟨none,Anchor.none_mem _,rfl⟩

end
end SPLP.Simplex
