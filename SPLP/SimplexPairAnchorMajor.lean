/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPairProjection
import SPLP.WolfeCorralAcceptance

namespace SPLP.Simplex
noncomputable section

theorem startPairAnchor_set (k : ℕ) (j : Fin k) :
    maintainedSet (wolfeVertices k) (Anchor.support (startPairIndices k j))=
      {wolfeVertices k none,startVertex k j 1,startVertex k j 2} := by
  ext v
  simp [maintainedSet,Anchor.support,startPairIndices,startVertex,eq_comm]

def startPairWarmWeights (k : ℕ) (_j : Fin k) : Option (Coord k) → ℝ
  | none => 0
  | some _ => 1/2

theorem startPairWarmWeights_sum (k : ℕ) (j : Fin k) :
    ∑ i ∈ Anchor.support (startPairIndices k j),startPairWarmWeights k j i=1 := by
  rw [Anchor.sum_support]
  simp [startPairWarmWeights,startPairIndices]

theorem startPairWarmWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (wolfeVertices k) (Anchor.support (startPairIndices k j)) (startPairWarmWeights k j)=
      pairMidpoint k j := by
  rw [weightedPoint,Anchor.sum_support]
  simp [startPairWarmWeights,startPairIndices,pairMidpoint,startVertex,smul_add]

/-- The second insertion from either r/s start is a legal, one-projection
major cycle acquiring exactly the anchor and the two level vertices. -/
theorem wolfe_pair_anchor_exists (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {startVertex k j 1,startVertex k j 2} (pairMidpoint k j)
      {wolfeVertices k none,startVertex k j 1,startVertex k j 2} (startPairAnchorPoint k j) 1 := by
  have hchoice := (pair_midpoint_enters_anchor k j ho).1
  let X := Anchor.support (startPairIndices k j)
  let W := startPairWarmWeights k j
  let U := startPairAnchorWeights k j
  have hc : CorrectionPath (AffineProjectionOn (wolfeVertices k)) X W X U [X] :=
    .accept (startPairAnchorWeights_projection k j) (fun i _ => startPairAnchorWeights_pos k j i)
  apply WolfeMajorCycle.of_fixed_labels (wolfeVertices k) (wolfeVertices_affineIndependent k)
    X X W U [X] (pair_midpoint_enters_anchor k j ho).2 _ _
    (startPairWarmWeights_sum k j) (startPairWarmWeights_point k j) _ _ hc
    (startPairAnchor_set k j) (startPairAnchorWeights_point k j)
  · rw [hchoice]
    exact startPairAnchor_set k j
  · intro i _
    cases i <;> norm_num [W,startPairWarmWeights]
  · intro i _ hi
    rw [hchoice] at hi
    have he := (wolfeVertices_affineIndependent k).injective hi
    subst i
    rfl
  · intro i _ hi
    cases i with
    | none => exact (hi hchoice.symm).elim
    | some i => norm_num [W,startPairWarmWeights]

/-- The same conclusion for every actual second-cycle execution, without
fixing internal labels, coefficients or deletion convention. -/
theorem wolfe_pair_anchor_unique (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o)
    {C : Set (EuclideanSpace ℝ (Option (Coord k)))} {y : EuclideanSpace ℝ (Option (Coord k))} {n : ℕ}
    (run : WolfeMajorCycle o {startVertex k j 1,startVertex k j 2} (pairMidpoint k j) C y n) :
    C={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧
      y=startPairAnchorPoint k j ∧ n=1 := by
  have hc := startPairAnchor_corral k j
  rw [startPairAnchor_set,← (pair_midpoint_enters_anchor k j ho).1] at hc
  have h := run.unique_at_corral hc
  rwa [(pair_midpoint_enters_anchor k j ho).1] at h

end
end SPLP.Simplex
