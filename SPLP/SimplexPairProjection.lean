/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPairMidpoint

namespace SPLP.Simplex
noncomputable section

/-- The two reference vertices at an arbitrary level, in the full input labels. -/
def startPairIndices (k : ℕ) (j : Fin k) : Finset (Coord k) :=
  {some (j,1),some (j,2)}

def startPairRefWeights (k : ℕ) (_j : Fin k) : Coord k → ℝ := fun _ => 1/2

def startPairReferencePoint (k : ℕ) (j : Fin k) : Space k :=
  EuclideanSpace.single (some (j,0)) (height (j.val+1))

theorem startPairRefWeights_sum (k : ℕ) (j : Fin k) :
    ∑ i ∈ startPairIndices k j,startPairRefWeights k j i=1 := by
  simp [startPairIndices,startPairRefWeights]

theorem startPairRefWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (vertices k) (startPairIndices k j) (startPairRefWeights k j)=
      startPairReferencePoint k j := by
  simp only [weightedPoint,startPairIndices,Finset.sum_pair (by simp : (some (j,1):Coord k)≠some (j,2)),
    startPairRefWeights,vertices_r,vertices_s,r,s,startPairReferencePoint]
  module

theorem startPairRefWeights_projection (k : ℕ) (j : Fin k) :
    AffineProjectionOn (vertices k) (startPairIndices k j) (startPairRefWeights k j) := by
  apply affineProjectionOn_of_stationarity _ _ _ (startPairRefWeights_sum k j) ((height (j.val+1))^2)
  intro i hi
  rw [startPairRefWeights_point]
  simp only [startPairIndices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;>
    simp [startPairReferencePoint,vertices_r,vertices_s,r,s,inner_add_left,inner_sub_left,
      EuclideanSpace.inner_single_right,pow_two]

/-- Exact NNLS coefficients; no completed-run hypothesis enters this certificate. -/
def startPairNNLSWeights (k : ℕ) (j : Fin k) : Coord k → ℝ :=
  canonicalNNLSWeights (vertices k) (nnlsWeight k) (startPairIndices k j) (startPairRefWeights k j)

theorem startPairNNLSWeights_projection (k : ℕ) (j : Fin k) :
    LeastSquaresProjectionOn (nnlsColumns k) Lift.target (startPairIndices k j) (startPairNNLSWeights k j) :=
  canonicalNNLSWeights_projection _ _ (nnlsWeight_pos k) _ _ (startPairRefWeights_projection k j)

theorem startPairNNLSWeights_pos (k : ℕ) (j : Fin k) (i : Coord k) :
    0 < startPairNNLSWeights k j i := by
  exact div_pos (mul_pos (Lift.scale_pos _) (by norm_num : (0:ℝ)<1/2)) (nnlsWeight_pos k i)

theorem startPairNNLSWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (nnlsColumns k) (startPairIndices k j) (startPairNNLSWeights k j)=
      Lift.spanPoint (startPairReferencePoint k j) := by
  have h := canonicalNNLSWeights_point (vertices k) (nnlsWeight k) (nnlsWeight_pos k)
    (startPairIndices k j) (startPairRefWeights k j) (startPairRefWeights_sum k j)
  rwa [startPairRefWeights_point] at h

def startPairAnchorWeights (k : ℕ) (j : Fin k) :=
  Anchor.weights (anchorRadius k) (startPairIndices k j) (startPairNNLSWeights k j)

def startPairAnchorPoint (k : ℕ) (j : Fin k) := Lift.residual (startPairReferencePoint k j)

theorem startPairAnchorWeights_pos (k : ℕ) (j : Fin k) (i : Option (Coord k)) :
    0 < startPairAnchorWeights k j i := by
  cases i with
  | none =>
    have h := anchor_mass_half k (startPairIndices k j) (startPairNNLSWeights k j)
      (anchor_projection_bound k _ _ (startPairNNLSWeights_projection k j))
    change 0 < Anchor.weights _ _ _ none
    linarith
  | some i => exact div_pos (startPairNNLSWeights_pos k j i) (anchorRadius_pos k)

theorem startPairAnchorWeights_projection (k : ℕ) (j : Fin k) :
    AffineProjectionOn (wolfeVertices k) (Anchor.support (startPairIndices k j)) (startPairAnchorWeights k j) :=
  Anchor.projection_forward (anchorRadius_pos k).ne' (startPairNNLSWeights_projection k j)

theorem startPairAnchorWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (wolfeVertices k) (Anchor.support (startPairIndices k j)) (startPairAnchorWeights k j)=
      startPairAnchorPoint k j := by
  rw [wolfeVertices,startPairAnchorWeights,Anchor.weightedPoint_eq _ _ (anchorRadius_pos k).ne',
    startPairNNLSWeights_point,Lift.spanPoint_sub_target]
  rfl

theorem startPairAnchor_corral (k : ℕ) (j : Fin k) :
    IsCorralAt (maintainedSet (wolfeVertices k) (Anchor.support (startPairIndices k j)))
      (startPairAnchorPoint k j) := by
  have hproj := startPairNNLSWeights_projection k j
  have hpoint : startPairAnchorPoint k j =
      weightedPoint (nnlsColumns k) (startPairIndices k j) (startPairNNLSWeights k j)-Lift.target := by
    rw [startPairNNLSWeights_point,Lift.spanPoint_sub_target]
    rfl
  have h := corral_on_of_positive_stationarity (wolfeVertices k) (wolfeVertices_affineIndependent k)
    (Anchor.support (startPairIndices k j)) (startPairAnchorWeights k j)
    (startPairAnchorWeights_projection k j).1 (fun i _ => startPairAnchorWeights_pos k j i)
    (‖startPairAnchorPoint k j‖^2) (by
      intro i hi
      rw [startPairAnchorWeights_point,hpoint]
      cases i with
      | none => exact Anchor.anchor_price hproj
      | some i =>
        have hn := Anchor.normal_on hproj i ((Anchor.some_mem _ i).mp hi)
        have hp := Anchor.vertex_price hproj (anchorRadius k) i
        change nnlsGradient (nnlsColumns k) Lift.target (startPairIndices k j) (startPairNNLSWeights k j) i=0 at hn
        rw [hn,mul_zero] at hp
        exact sub_eq_zero.mp hp)
  rwa [startPairAnchorWeights_point] at h

end
end SPLP.Simplex
