/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPSWolfeMajor

namespace SPLP.Simplex
noncomputable section

theorem wolfe_p_later_three_cycle_exists (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j 0) 3) := by
  refine ⟨{
    point := fun m => if m=0 then startVertex k j 0 else if m=1 then firstPairPoint k j 0
      else if m=2 then startPSAnchorPoint k j else startPairAnchorPoint k j
    corral := fun m => if m=0 then {startVertex k j 0} else if m=1 then {startVertex k j 0,startVertex k j 2}
      else if m=2 then {wolfeVertices k none,startVertex k j 0,startVertex k j 2}
      else {wolfeVertices k none,startVertex k j 1,startVertex k j 2}
    minorCount := fun m => if m=2 then 2 else 1
    initial := by simp
    initial_corral := by simp
    step := ?_ }⟩
  intro m hm
  interval_cases m
  · simpa only [Nat.reduceAdd,ite_true,ite_false,show ¬(1:ℕ)=0 by decide,show (1:ℕ)=1 from rfl,
      show (0:ℕ)=0 from rfl,show ¬(0:ℕ)=2 by decide,show startPartner 0=2 from rfl] using wolfe_first_pair_exists k j 0 ho
  · simpa using wolfe_ps_anchor_exists k j hj ho
  · simpa using wolfe_start_ps_major_exists k j ho

theorem wolfe_p_later_prefix_three (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 3≤N) :
    run.corral 3={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point 3=startPairAnchorPoint k j ∧ run.minorCount 0=1 ∧ run.minorCount 1=1 ∧ run.minorCount 2=2 := by
  obtain ⟨hC,hy,hn₀,hn₁⟩ := wolfe_p_later_prefix_two k j hj ho run (by omega)
  have hs := run.step 2 (by omega)
  rw [hC,hy] at hs
  obtain ⟨hC₃,hy₃,hn₂⟩ := wolfe_start_ps_major_unique k j ho hs
  exact ⟨hC₃,hy₃,hn₀,hn₁,hn₂⟩

/-- Both p-start routes reach the identical anchored r/s state after
three actual major cycles, with their respective exact minor counts. -/
theorem wolfe_p_prefix_three (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 3≤N) :
    run.corral 3={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point 3=startPairAnchorPoint k j ∧ run.minorCount 0=1 ∧
      run.minorCount 1=(if j.val=0 then 2 else 1) ∧ run.minorCount 2=(if j.val=0 then 1 else 2) := by
  by_cases hj : j.val=0
  · simpa only [if_pos hj] using wolfe_p_first_level_prefix_three k j hj ho run hN
  · simpa only [if_neg hj] using wolfe_p_later_prefix_three k j (by omega) ho run hN

theorem wolfe_p_three_cycle_exists (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) : Nonempty (WolfePrefix o (startVertex k j 0) 3) := by
  by_cases hj : j.val=0
  · exact wolfe_p_first_level_three_cycle_exists k j hj ho
  · exact wolfe_p_later_three_cycle_exists k j (by omega) ho

theorem wolfe_p_anchor_retained (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (m : ℕ) (hm₃ : 3≤m) (hm : m≤N) :
    wolfeVertices k none ∈ run.corral m := by
  by_cases hj : j.val=0
  · exact wolfe_p_first_level_anchor_retained k j hj ho run m hm₃ hm
  · exact wolfe_p_later_anchor_retained k j (by omega) ho run m (by omega) hm

/-- No legal p-start run can satisfy the stopping test before acquisition. -/
theorem wolfe_p_run_at_least_three (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (startVertex k j 0) N) : 3≤N := by
  by_cases hj : j.val=0
  · exact wolfe_p_first_level_run_at_least_three k j hj ho run
  · by_contra hN
    have hc : N=0 ∨ N=1 ∨ N=2 := by omega
    rcases hc with rfl | rfl | rfl
    · have hs := run.terminal
      rw [run.initial] at hs
      exact not_lt_of_ge hs (wolfe_level_start_entering k j 0 ho).2
    · exact not_lt_of_ge run.terminal (wolfe_p_prefix_second_entering k j ho run.toPrefix (by decide)).2
    · have hy : run.point 2=startPSAnchorPoint k j :=
        (wolfe_p_later_prefix_two k j (by omega) ho run.toPrefix (by decide)).2.1
      have hs := run.terminal
      rw [hy,wolfe_start_ps_next_r k j ho] at hs
      exact not_lt_of_ge hs (wolfe_start_ps_strict k j).1

end
end SPLP.Simplex
