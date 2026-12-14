/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSChoice

namespace SPLP.Simplex
noncomputable section

/-- The p/s reference support at an arbitrary level, in the full input labels. -/
def startPSIndices (k : ℕ) (j : Fin k) : Finset (Coord k) :=
  {some (j,0),some (j,2)}

def startPSRefWeights (k : ℕ) (j : Fin k) (i : Coord k) : ℝ :=
  if i=some (j,0) then NegativePair.theta (p j) (s j) else 1-NegativePair.theta (p j) (s j)

def startPSReferencePoint (k : ℕ) (j : Fin k) : Space k := NegativePair.point (p j) (s j)

theorem start_ps_reference_negative (k : ℕ) (j : Fin k) : inner ℝ (p j) (s j)<0 := by
  rw [real_inner_comm (s j) (p j),s_inner_p_same]
  have hH := start_height_sq_le_one (j.val+1)
  have hM := (parameter_slack j.val).2.2.2.2
  nlinarith

theorem startPSRefWeights_pos (k : ℕ) (j : Fin k) (i : Coord k) : 0<startPSRefWeights k j i := by
  have ht := NegativePair.theta_bounds (start_ps_reference_negative k j)
  unfold startPSRefWeights
  split_ifs
  · exact ht.1
  · exact sub_pos.mpr ht.2

theorem startPSRefWeights_sum (k : ℕ) (j : Fin k) :
    ∑ i ∈ startPSIndices k j,startPSRefWeights k j i=1 := by
  simp [startPSIndices,startPSRefWeights]

theorem startPSRefWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (vertices k) (startPSIndices k j) (startPSRefWeights k j)=startPSReferencePoint k j := by
  simp [weightedPoint,startPSIndices,startPSRefWeights,startPSReferencePoint,NegativePair.point]

theorem startPSRefWeights_projection (k : ℕ) (j : Fin k) :
    AffineProjectionOn (vertices k) (startPSIndices k j) (startPSRefWeights k j) := by
  apply affineProjectionOn_of_stationarity _ _ _ (startPSRefWeights_sum k j) (‖startPSReferencePoint k j‖^2)
  intro i hi
  rw [startPSRefWeights_point]
  simp only [startPSIndices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact NegativePair.left_price (start_ps_reference_negative k j)
  · exact NegativePair.right_price (start_ps_reference_negative k j)

/-- Exact NNLS coefficients; no completed-run hypothesis enters this certificate. -/
def startPSNNLSWeights (k : ℕ) (j : Fin k) : Coord k → ℝ :=
  canonicalNNLSWeights (vertices k) (nnlsWeight k) (startPSIndices k j) (startPSRefWeights k j)

theorem startPSNNLSWeights_projection (k : ℕ) (j : Fin k) :
    LeastSquaresProjectionOn (nnlsColumns k) Lift.target (startPSIndices k j) (startPSNNLSWeights k j) :=
  canonicalNNLSWeights_projection _ _ (nnlsWeight_pos k) _ _ (startPSRefWeights_projection k j)

theorem startPSNNLSWeights_pos (k : ℕ) (j : Fin k) (i : Coord k) :
    0 < startPSNNLSWeights k j i := by
  exact div_pos (mul_pos (Lift.scale_pos _) (startPSRefWeights_pos k j i)) (nnlsWeight_pos k i)

theorem startPSNNLSWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (nnlsColumns k) (startPSIndices k j) (startPSNNLSWeights k j)=
      Lift.spanPoint (startPSReferencePoint k j) := by
  have h := canonicalNNLSWeights_point (vertices k) (nnlsWeight k) (nnlsWeight_pos k)
    (startPSIndices k j) (startPSRefWeights k j) (startPSRefWeights_sum k j)
  rwa [startPSRefWeights_point] at h

def startPSAnchorWeights (k : ℕ) (j : Fin k) :=
  Anchor.weights (anchorRadius k) (startPSIndices k j) (startPSNNLSWeights k j)

def startPSAnchorPoint (k : ℕ) (j : Fin k) := Lift.residual (startPSReferencePoint k j)

theorem startPSAnchorWeights_pos (k : ℕ) (j : Fin k) (i : Option (Coord k)) :
    0 < startPSAnchorWeights k j i := by
  cases i with
  | none =>
    have h := anchor_mass_half k (startPSIndices k j) (startPSNNLSWeights k j)
      (anchor_projection_bound k _ _ (startPSNNLSWeights_projection k j))
    change 0 < Anchor.weights _ _ _ none
    linarith
  | some i => exact div_pos (startPSNNLSWeights_pos k j i) (anchorRadius_pos k)

theorem startPSAnchorWeights_projection (k : ℕ) (j : Fin k) :
    AffineProjectionOn (wolfeVertices k) (Anchor.support (startPSIndices k j)) (startPSAnchorWeights k j) :=
  Anchor.projection_forward (anchorRadius_pos k).ne' (startPSNNLSWeights_projection k j)

theorem startPSAnchorWeights_point (k : ℕ) (j : Fin k) :
    weightedPoint (wolfeVertices k) (Anchor.support (startPSIndices k j)) (startPSAnchorWeights k j)=
      startPSAnchorPoint k j := by
  rw [wolfeVertices,startPSAnchorWeights,Anchor.weightedPoint_eq _ _ (anchorRadius_pos k).ne',
    startPSNNLSWeights_point,Lift.spanPoint_sub_target]
  rfl

theorem startPSAnchor_corral (k : ℕ) (j : Fin k) :
    IsCorralAt (maintainedSet (wolfeVertices k) (Anchor.support (startPSIndices k j)))
      (startPSAnchorPoint k j) := by
  have hproj := startPSNNLSWeights_projection k j
  have hpoint : startPSAnchorPoint k j =
      weightedPoint (nnlsColumns k) (startPSIndices k j) (startPSNNLSWeights k j)-Lift.target := by
    rw [startPSNNLSWeights_point,Lift.spanPoint_sub_target]
    rfl
  have h := corral_on_of_positive_stationarity (wolfeVertices k) (wolfeVertices_affineIndependent k)
    (Anchor.support (startPSIndices k j)) (startPSAnchorWeights k j)
    (startPSAnchorWeights_projection k j).1 (fun i _ => startPSAnchorWeights_pos k j i)
    (‖startPSAnchorPoint k j‖^2) (by
      intro i hi
      rw [startPSAnchorWeights_point,hpoint]
      cases i with
      | none => exact Anchor.anchor_price hproj
      | some i =>
        have hn := Anchor.normal_on hproj i ((Anchor.some_mem _ i).mp hi)
        have hp := Anchor.vertex_price hproj (anchorRadius k) i
        change nnlsGradient (nnlsColumns k) Lift.target (startPSIndices k j) (startPSNNLSWeights k j) i=0 at hn
        rw [hn,mul_zero] at hp
        exact sub_eq_zero.mp hp)
  rwa [startPSAnchorWeights_point] at h

end
end SPLP.Simplex
