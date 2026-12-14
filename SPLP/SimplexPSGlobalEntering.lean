/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPSPadding

namespace SPLP.Simplex
noncomputable section

/-- Strict old oracle uniqueness survives padding at every stable affine
projection, including states acquired from noncanonical starting vertices. -/
theorem padded_strict_entering (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) (i : Coord k)
    (hneg : nnlsPrice k (weightedPoint (vertices k) A w) i<0)
    (hu : ∀ l : Coord k,l≠i → nnlsPrice k (weightedPoint (vertices k) A w) i<
      nnlsPrice k (weightedPoint (vertices k) A w) l) :
    nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A w)) (padIndex k i)<0 ∧
    ∀ l : Coord (k+1),l≠padIndex k i →
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A w)) (padIndex k i)<
        nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A w)) l := by
  refine ⟨by rwa [padded_old_price],?_⟩
  intro l hl
  rcases coord_old_or_new k l with ⟨l,rfl⟩ | rfl | rfl | rfl
  · rw [padded_old_price,padded_old_price]
    exact hu l (fun he => hl (congrArg (padIndex k) he))
  · exact padded_negative_below_new k A w hw i hneg 0
  · exact padded_negative_below_new k A w hw i hneg 1
  · exact padded_negative_below_new k A w hw i hneg 2

/-- The p/s stable point at any level uniquely selects that level's r,
against every input column, including all later levels. -/
theorem start_ps_unique_nnls_entering (k : ℕ) (j : Fin k) :
    nnlsPrice k (startPSReferencePoint k j) (some (j,1))<0 ∧
    ∀ i : Coord k,i≠some (j,1) → nnlsPrice k (startPSReferencePoint k j) (some (j,1))<
      nnlsPrice k (startPSReferencePoint k j) i := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [startPSReferencePoint_last,newRIndex] using psPoint_unique_nnls_entering k
    · have hh := ih j
      have h := padded_strict_entering k (startPSIndices k j) (startPSRefWeights k j)
        (startPSRefWeights_projection k j) (some (j,1))
        (by rw [startPSRefWeights_point]; exact hh.1)
        (by rw [startPSRefWeights_point]; exact hh.2)
      rw [startPSRefWeights_point,pad_startPSReferencePoint] at h
      exact h

theorem start_ps_nnls_gradient (k : ℕ) (j : Fin k) (i : Coord k) :
    nnlsGradient (nnlsColumns k) Lift.target (startPSIndices k j) (startPSNNLSWeights k j) i=
      nnlsPrice k (startPSReferencePoint k j) i := by
  unfold nnlsGradient
  rw [startPSNNLSWeights_point]
  rfl

/-- A valid actual Wolfe oracle must insert r from the acquired anchored
p/s state, regardless of the ambient number of later levels. -/
theorem wolfe_start_ps_next_r (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (startPSAnchorPoint k j)=startVertex k j 1 := by
  have hu := start_ps_unique_nnls_entering k j
  have h := Anchor.oracle_at_unique_gradient (anchorRadius_pos k) ho (startPSNNLSWeights_projection k j)
    (some (j,1)) (by rw [start_ps_nnls_gradient];exact hu.1)
    (by intro i hi;rw [start_ps_nnls_gradient,start_ps_nnls_gradient];exact hu.2 i hi)
  rw [startPSNNLSWeights_point,Lift.spanPoint_sub_target] at h
  exact h

end
end SPLP.Simplex
