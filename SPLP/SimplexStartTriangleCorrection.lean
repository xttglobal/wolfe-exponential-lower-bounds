/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartTriangle
import SPLP.SingleNegativeCorrection

namespace SPLP.Simplex
noncomputable section

theorem startVertex_affineIndependent (k : ℕ) (j : Fin k) : AffineIndependent ℝ (startVertex k j) := by
  let e : Fin 3 ↪ Option (Coord k) := ⟨fun t => some (some (j,t)),by intro x y h; simpa using h⟩
  exact (wolfeVertices_affineIndependent k).comp_embedding e

def startTriangleWarm (k : ℕ) (j : Fin k) : Fin 3 → ℝ :=
  ![NegativePair.theta (startVertex k j 0) (startVertex k j 2),0,
    1-NegativePair.theta (startVertex k j 0) (startVertex k j 2)]

theorem startTriangleWarm_sum (k : ℕ) (j : Fin k) : ∑ i,startTriangleWarm k j i=1 := by
  simp [startTriangleWarm,Fin.sum_univ_three]

theorem startTriangleWarm_point (k : ℕ) (j : Fin k) :
    weightedPoint (startVertex k j) Finset.univ (startTriangleWarm k j)=firstPairPoint k j 0 := by
  simp [weightedPoint,startTriangleWarm,Fin.sum_univ_three,firstPairPoint,startPartner,NegativePair.point]

theorem startTriangleWarm_nonneg (k : ℕ) (j : Fin k) (i : Fin 3) : 0≤startTriangleWarm k j i := by
  have h := NegativePair.theta_bounds (first_pair_negative k j 0)
  fin_cases i
  · exact h.1.le
  · exact le_rfl
  · exact (sub_pos.mpr h.2).le

theorem startTriangleWarm_pos (k : ℕ) (j : Fin k) (i : Fin 3) (hi : i≠1) : 0<startTriangleWarm k j i := by
  have h := NegativePair.theta_bounds (first_pair_negative k j 0)
  have hc : i=0 ∨ i=2 := by omega
  rcases hc with rfl | rfl
  · exact h.1
  · exact sub_pos.mpr h.2

theorem startTriangle_pair_set (k : ℕ) (j : Fin k) :
    maintainedSet (startVertex k j) (Finset.univ\{0})={startVertex k j 1,startVertex k j 2} := by
  have hset : (Finset.univ : Finset (Fin 3))\{0}={1,2} := by decide
  rw [hset]
  ext x
  simp [maintainedSet,eq_comm]

/-- The actual correction after adjoining r to p/s deletes p alone and
accepts the r/s segment on its second projection, under either deletion rule. -/
theorem start_triangle_correction (k : ℕ) (j : Fin k) :
    (∃ u, MinorCorrection (startVertex k j) Finset.univ (startTriangleWarm k j) (Finset.univ\{0}) u 2 ∧
      weightedPoint (startVertex k j) (Finset.univ\{0}) u=pairMidpoint k j) ∧
    (∀ B u n, MinorCorrection (startVertex k j) Finset.univ (startTriangleWarm k j) B u n →
      B=Finset.univ\{0} ∧ n=2 ∧ weightedPoint (startVertex k j) B u=pairMidpoint k j) := by
  have hp := startVertex_affineIndependent k j
  have hc : IsCorralAt (maintainedSet (startVertex k j) (Finset.univ\{0})) (pairMidpoint k j) := by
    rw [startTriangle_pair_set]
    have h := NegativePair.corral (first_pair_negative k j 1)
    change IsCorralAt {startVertex k j 1,startVertex k j 2} (firstPairPoint k j 1) at h
    rwa [first_r_pair_point] at h
  apply single_negative_correction hp (Finset.mem_univ 0)
    (startTriangleWarm_pos k j 0 (by decide)) (startTriangleWeights_signs k j).1
    (fun i _ => startTriangleWarm_nonneg k j i) _ (start_triangle_projection k j).1 _ hc
  · intro i _ hi
    have hcase : i=1 ∨ i=2 := by omega
    rcases hcase with rfl | rfl
    · exact (startTriangleWeights_signs k j).2.1
    · exact (startTriangleWeights_signs k j).2.2
  · intro Z hZ
    apply projection_weights_eq hp hZ (startTriangleWeights_sum k j)
    simpa only [maintainedSet_univ,weightedPoint] using (start_triangle_projection k j).2

end
end SPLP.Simplex
