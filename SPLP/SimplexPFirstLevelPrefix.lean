/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPFirstLevelMajor

namespace SPLP.Simplex
noncomputable section

theorem wolfe_p_first_level_prefix_two (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 2≤N) :
    run.corral 2={startVertex k j 1,startVertex k j 2} ∧ run.point 2=pairMidpoint k j ∧
      run.minorCount 0=1 ∧ run.minorCount 1=2 := by
  obtain ⟨hC,hy,hn⟩ := wolfe_level_prefix_first k j 0 ho run (by omega)
  have h := run.step 1 (by omega)
  rw [hC,hy] at h
  obtain ⟨hC₂,hy₂,hn₂⟩ := wolfe_p_first_level_second_unique k j hj ho h
  exact ⟨hC₂,hy₂,hn,hn₂⟩

/-- At printed level one a legal three-cycle acquisition exists, with
minor counts 1, 2, 1 and no prescribed tie-breaking convention. -/
theorem wolfe_p_first_level_three_cycle_exists (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j 0) 3) := by
  refine ⟨{
    point := fun m => if m=0 then startVertex k j 0 else if m=1 then firstPairPoint k j 0
      else if m=2 then pairMidpoint k j else startPairAnchorPoint k j
    corral := fun m => if m=0 then {startVertex k j 0} else if m=1 then {startVertex k j 0,startVertex k j 2}
      else if m=2 then {startVertex k j 1,startVertex k j 2} else {wolfeVertices k none,startVertex k j 1,startVertex k j 2}
    minorCount := fun m => if m=1 then 2 else 1
    initial := by simp
    initial_corral := by simp
    step := ?_ }⟩
  intro m hm
  interval_cases m
  · simpa only [Nat.reduceAdd,ite_true,ite_false,show ¬(1:ℕ)=0 by decide,show (1:ℕ)=1 from rfl,
      show (0:ℕ)=0 from rfl,show ¬(0:ℕ)=1 by decide,show startPartner 0=2 from rfl] using wolfe_first_pair_exists k j 0 ho
  · simpa using wolfe_p_first_level_second_exists k j hj ho
  · simpa using wolfe_pair_anchor_exists k j ho

/-- Every actual level-one p-start prefix reaches the asserted anchored
r/s corral after the third major cycle. -/
theorem wolfe_p_first_level_prefix_three (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 3≤N) :
    run.corral 3={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point 3=startPairAnchorPoint k j ∧ run.minorCount 0=1 ∧ run.minorCount 1=2 ∧ run.minorCount 2=1 := by
  obtain ⟨hC,hy,hn₀,hn₁⟩ := wolfe_p_first_level_prefix_two k j hj ho run (by omega)
  have h := run.step 2 (by omega)
  rw [hC,hy] at h
  obtain ⟨hC₃,hy₃,hn₂⟩ := wolfe_pair_anchor_unique k j ho h
  exact ⟨hC₃,hy₃,hn₀,hn₁,hn₂⟩

theorem wolfe_p_first_level_anchor_first_time (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 3≤N) :
    (∀ m<3,wolfeVertices k none ∉ run.corral m) ∧ wolfeVertices k none ∈ run.corral 3 := by
  have hne (s : Fin 3) : wolfeVertices k none≠startVertex k j s := by
    intro h
    have he := (wolfeVertices_affineIndependent k).injective h
    cases he
  constructor
  · intro m hm
    interval_cases m
    · rw [run.initial_corral]; simpa using hne 0
    · rw [(wolfe_level_prefix_first k j 0 ho run (by omega)).1]
      simp only [show startPartner 0=2 from rfl,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      exact ⟨hne 0,hne 2⟩
    · rw [(wolfe_p_first_level_prefix_two k j hj ho run (by omega)).1]
      simp [hne]
  · rw [(wolfe_p_first_level_prefix_three k j hj ho run hN).1]
    simp

theorem wolfe_p_first_level_anchor_retained (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (m : ℕ) (hm₃ : 3≤m) (hm : m≤N) :
    wolfeVertices k none ∈ run.corral m := by
  obtain ⟨hC,hy,_,_,_⟩ := wolfe_p_first_level_prefix_three k j hj ho run (by omega)
  rw [← startPairAnchor_set] at hC
  have hy' : run.point 3=weightedPoint (nnlsColumns k) (startPairIndices k j) (startPairNNLSWeights k j)-Lift.target := by
    rw [hy,startPairNNLSWeights_point,Lift.spanPoint_sub_target]
    rfl
  obtain ⟨B,u,_,_,hB,_⟩ := Anchor.prefix_state_from (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k)
    (anchorRadius_eq k) (anchor_projection_bound k) ho run (startPairNNLSWeights_projection k j)
    (fun i _ => startPairNNLSWeights_pos k j i) hC hy' m hm₃ hm
  rw [hB]
  exact ⟨none,Anchor.none_mem _,rfl⟩

/-- The stopping test cannot terminate a level-one p-start run before
the three proved acquisition cycles. -/
theorem wolfe_p_first_level_run_at_least_three (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j 0) N) : 3≤N := by
  by_contra hN
  have hc : N=0 ∨ N=1 ∨ N=2 := by omega
  rcases hc with rfl | rfl | rfl
  · have hs := run.terminal
    rw [run.initial] at hs
    exact not_lt_of_ge hs (wolfe_level_start_entering k j 0 ho).2
  · have hs := (wolfe_p_prefix_second_entering k j ho run.toPrefix (by decide)).2
    exact not_lt_of_ge run.terminal hs
  · have hy : run.point 2=pairMidpoint k j :=
      (wolfe_p_first_level_prefix_two k j hj ho run.toPrefix (by decide)).2.1
    have hs := run.terminal
    rw [hy] at hs
    exact not_lt_of_ge hs (pair_midpoint_enters_anchor k j ho).2

end
end SPLP.Simplex
