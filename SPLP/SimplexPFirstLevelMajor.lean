/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartTriangleCorrection

namespace SPLP.Simplex
noncomputable section

theorem wolfe_p_first_level_second_r (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (firstPairPoint k j 0)=startVertex k j 1 := by
  simpa only [startPSChoice,if_pos hj,startVertex] using (wolfe_p_start_second_entering k j ho).1

theorem startTriangle_range (k : ℕ) (j : Fin k) :
    Set.range (startVertex k j)=insert (startVertex k j 1) {startVertex k j 0,startVertex k j 2} := by
  ext v
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩

/-- At printed level one, the second actual major cycle inserts r,
deletes p alone, and completes at the unanchored r/s midpoint. -/
theorem wolfe_p_first_level_second_exists (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {startVertex k j 0,startVertex k j 2} (firstPairPoint k j 0)
      {startVertex k j 1,startVertex k j 2} (pairMidpoint k j) 2 := by
  obtain ⟨u,hminor,hpoint⟩ := (start_triangle_correction k j).1
  have hchoice := wolfe_p_first_level_second_r k j hj ho
  have hp := startVertex_affineIndependent k j
  refine ⟨(wolfe_p_start_second_entering k j ho).2,Fin 3,inferInstance,inferInstance,
    startVertex k j,startTriangleWarm k j,Finset.univ\{0},u,?_,hp,
    startTriangleWarm_nonneg k j,startTriangleWarm_sum k j,startTriangleWarm_point k j,?_,?_,
    hminor,startTriangle_pair_set k j,hpoint⟩
  · rw [hchoice]; exact startTriangle_range k j
  · intro i hi
    rw [hchoice] at hi
    have he := hp.injective hi
    subst i
    rfl
  · intro i hi
    apply startTriangleWarm_pos k j i
    intro he
    subst i
    exact hi hchoice.symm

theorem wolfe_p_first_level_second_unique (k : ℕ) (j : Fin k) (hj : j.val=0)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o)
    {C : Set (EuclideanSpace ℝ (Option (Coord k)))} {y : EuclideanSpace ℝ (Option (Coord k))} {n : ℕ}
    (run : WolfeMajorCycle o {startVertex k j 0,startVertex k j 2} (firstPairPoint k j 0) C y n) :
    C={startVertex k j 1,startVertex k j 2} ∧ y=pairMidpoint k j ∧ n=2 := by
  have hX : maintainedSet (startVertex k j) Finset.univ=
      insert (o (firstPairPoint k j 0)) {startVertex k j 0,startVertex k j 2} := by
    rw [maintainedSet_univ,wolfe_p_first_level_second_r k j hj ho,startTriangle_range]
  obtain ⟨B,U,path,hlen,hcorr,hC,hy⟩ := run.fixed_labels (startVertex k j) (startVertex_affineIndependent k j)
    Finset.univ (startTriangleWarm k j) hX (startTriangleWarm_sum k j) (startTriangleWarm_point k j)
  have hm := hcorr.to_minor
  rw [hlen] at hm
  obtain ⟨hB,hn,hpoint⟩ := (start_triangle_correction k j).2 B U n hm
  refine ⟨?_,hy.symm.trans hpoint,hn⟩
  rw [← hC,hB,startTriangle_pair_set]

end
end SPLP.Simplex
