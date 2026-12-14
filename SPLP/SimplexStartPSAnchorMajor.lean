/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSProjection
import SPLP.WolfeCorralAcceptance

namespace SPLP.Simplex
noncomputable section

theorem startPSAnchor_set (k : ℕ) (j : Fin k) :
    maintainedSet (wolfeVertices k) (Anchor.support (startPSIndices k j))=
      {wolfeVertices k none,startVertex k j 0,startVertex k j 2} := by
  ext v
  simp [maintainedSet,Anchor.support,startPSIndices,startVertex,eq_comm]

def startPSWarmWeights (k : ℕ) (j : Fin k) : Option (Coord k) → ℝ
  | none => 0
  | some i => if i=some (j,0) then NegativePair.theta (startVertex k j 0) (startVertex k j 2)
    else 1-NegativePair.theta (startVertex k j 0) (startVertex k j 2)

theorem startPSWarmWeights_some_pos (k : ℕ) (j : Fin k) (i : Coord k) :
    0<startPSWarmWeights k j (some i) := by
  have h := NegativePair.theta_bounds (first_pair_negative k j 0)
  dsimp only [startPSWarmWeights]
  split_ifs
  · exact h.1
  · exact sub_pos.mpr h.2

theorem startPSWarmWeights_sum (k : ℕ) (j : Fin k) :
    ∑ i ∈ Anchor.support (startPSIndices k j),startPSWarmWeights k j i=1 := by
  rw [Anchor.sum_support]
  simp [startPSWarmWeights,startPSIndices]

theorem startPSWarmWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (wolfeVertices k) (Anchor.support (startPSIndices k j)) (startPSWarmWeights k j)=
      firstPairPoint k j 0 := by
  rw [weightedPoint,Anchor.sum_support]
  simp [startPSWarmWeights,startPSIndices,firstPairPoint,startPartner,NegativePair.point,startVertex]

theorem wolfe_p_start_second_anchor (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (firstPairPoint k j 0)=wolfeVertices k none ∧
      inner ℝ (o (firstPairPoint k j 0)) (firstPairPoint k j 0)<‖firstPairPoint k j 0‖^2 := by
  simpa only [startPSChoice,if_neg (show j.val≠0 by omega)] using wolfe_p_start_second_entering k j ho

/-- At every higher-level p start, the second major cycle acquires
exactly the anchored p/s corral in one projection. -/
theorem wolfe_ps_anchor_exists (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {startVertex k j 0,startVertex k j 2} (firstPairPoint k j 0)
      {wolfeVertices k none,startVertex k j 0,startVertex k j 2} (startPSAnchorPoint k j) 1 := by
  have hchoice := (wolfe_p_start_second_anchor k j hj ho).1
  let X := Anchor.support (startPSIndices k j)
  let W := startPSWarmWeights k j
  let U := startPSAnchorWeights k j
  have hc : CorrectionPath (AffineProjectionOn (wolfeVertices k)) X W X U [X] :=
    .accept (startPSAnchorWeights_projection k j) (fun i _ => startPSAnchorWeights_pos k j i)
  apply WolfeMajorCycle.of_fixed_labels (wolfeVertices k) (wolfeVertices_affineIndependent k)
    X X W U [X] (wolfe_p_start_second_anchor k j hj ho).2 _ _
    (startPSWarmWeights_sum k j) (startPSWarmWeights_point k j) _ _ hc
    (startPSAnchor_set k j) (startPSAnchorWeights_point k j)
  · rw [hchoice]
    exact startPSAnchor_set k j
  · intro i _
    cases i with
    | none => exact le_rfl
    | some i => exact (startPSWarmWeights_some_pos k j i).le
  · intro i _ hi
    rw [hchoice] at hi
    have he := (wolfeVertices_affineIndependent k).injective hi
    subst i
    rfl
  · intro i _ hi
    cases i with
    | none => exact (hi hchoice.symm).elim
    | some i => exact startPSWarmWeights_some_pos k j i

/-- The same conclusion for every actual second-cycle execution, without
fixing internal labels, coefficients or deletion convention. -/
theorem wolfe_ps_anchor_unique (k : ℕ) (j : Fin k) (hj : 1 ≤ j.val)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o)
    {C : Set (EuclideanSpace ℝ (Option (Coord k)))} {y : EuclideanSpace ℝ (Option (Coord k))} {n : ℕ}
    (run : WolfeMajorCycle o {startVertex k j 0,startVertex k j 2} (firstPairPoint k j 0) C y n) :
    C={wolfeVertices k none,startVertex k j 0,startVertex k j 2} ∧
      y=startPSAnchorPoint k j ∧ n=1 := by
  have hc := startPSAnchor_corral k j
  rw [startPSAnchor_set,← (wolfe_p_start_second_anchor k j hj ho).1] at hc
  have h := run.unique_at_corral hc
  rwa [(wolfe_p_start_second_anchor k j hj ho).1] at h

end
end SPLP.Simplex
