/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPAcquisition

namespace SPLP.Simplex
noncomputable section

def startAcquisitionCycles (t : Fin 3) : ℕ := if t=0 then 3 else 2

/-- Every starting level vertex reaches the same anchored pair after
exactly the printed two or three major cycles. -/
theorem wolfe_level_acquisition (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : startAcquisitionCycles t≤N) :
    run.corral (startAcquisitionCycles t)={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      run.point (startAcquisitionCycles t)=startPairAnchorPoint k j := by
  by_cases ht : t=0
  · subst t
    have h := wolfe_p_prefix_three k j ho run hN
    exact ⟨h.1,h.2.1⟩
  · have hN' : 2≤N := by simpa [startAcquisitionCycles,ht] using hN
    have h := wolfe_rs_prefix_two k j t ht ho run hN'
    simpa only [startAcquisitionCycles,if_neg ht] using And.intro h.1 h.2.1

theorem wolfe_level_acquisition_exists (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfePrefix o (startVertex k j t) (startAcquisitionCycles t)) := by
  by_cases ht : t=0
  · subst t; exact wolfe_p_three_cycle_exists k j ho
  · simpa only [startAcquisitionCycles,if_neg ht] using wolfe_rs_two_cycle_exists k j t ht ho

theorem wolfe_p_pair_first_time (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j 0) N) (hN : 3≤N) :
    ∀ m<3,run.corral m≠{wolfeVertices k none,startVertex k j 1,startVertex k j 2} := by
  have ha (s : Fin 3) : wolfeVertices k none≠startVertex k j s := by
    intro h
    have he := (wolfeVertices_affineIndependent k).injective h
    cases he
  have hrp : startVertex k j 1≠startVertex k j 0 :=
    fun h => (by decide : (1:Fin 3)≠0) ((startVertex_affineIndependent k j).injective h)
  have hrs : startVertex k j 1≠startVertex k j 2 :=
    fun h => (by decide : (1:Fin 3)≠2) ((startVertex_affineIndependent k j).injective h)
  intro m hm he
  have hanchor : wolfeVertices k none∈run.corral m := by rw [he];simp
  interval_cases m
  · rw [run.initial_corral] at hanchor
    exact ha 0 (Set.mem_singleton_iff.mp hanchor)
  · rw [(wolfe_level_prefix_first k j 0 ho run (by omega)).1] at hanchor
    change wolfeVertices k none∈({startVertex k j 0,startVertex k j 2} : Set _) at hanchor
    simp [ha] at hanchor
  · by_cases hj : j.val=0
    · exact (wolfe_p_first_level_anchor_first_time k j hj ho run hN).1 2 (by decide) hanchor
    · have hr : startVertex k j 1∈run.corral 2 := by rw [he];simp
      rw [(wolfe_p_later_prefix_two k j (by omega) ho run (by omega)).1] at hr
      simp [Ne.symm (ha 1),hrp,hrs] at hr

/-- Exactness also excludes an earlier visit to the final pair corral. -/
theorem wolfe_level_pair_first_time (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : startAcquisitionCycles t≤N) :
    ∀ m<startAcquisitionCycles t,
      run.corral m≠{wolfeVertices k none,startVertex k j 1,startVertex k j 2} := by
  by_cases ht : t=0
  · subst t; exact wolfe_p_pair_first_time k j ho run hN
  · have hN' : 2≤N := by simpa [startAcquisitionCycles,ht] using hN
    have hh := wolfe_rs_anchor_first_time k j t ht ho run hN'
    simp only [startAcquisitionCycles,if_neg ht]
    intro m hm he
    have ha : wolfeVertices k none∈run.corral m := by rw [he];simp
    interval_cases m
    · exact hh.1 ha
    · exact hh.2.1 ha

end
end SPLP.Simplex
