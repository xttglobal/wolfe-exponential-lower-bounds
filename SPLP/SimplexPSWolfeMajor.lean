/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPSNNLSMajor

namespace SPLP.Simplex
noncomputable section

theorem startPSAnchorPoint_eq (k : ℕ) (j : Fin k) : startPSAnchorPoint k j=
    weightedPoint (nnlsColumns k) (startPSIndices k j) (startPSNNLSWeights k j)-Lift.target := by
  rw [startPSNNLSWeights_point,Lift.spanPoint_sub_target]
  rfl

/-- The verified last update is a genuine Wolfe cycle on the literal
anchored input at any ambient dimension, with exactly two projections. -/
theorem wolfe_start_ps_major_exists (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {wolfeVertices k none,startVertex k j 0,startVertex k j 2} (startPSAnchorPoint k j)
      {wolfeVertices k none,startVertex k j 1,startVertex k j 2} (startPairAnchorPoint k j) 2 := by
  obtain ⟨U,path,hlen,hstep⟩ := (start_ps_nnls_major k j).1
  have hU := hstep.output_projection.1
  obtain ⟨i,hi,hneg,hmin,hcorr⟩ := hstep
  have hie : i=some (j,1) := by
    by_contra hne
    have h := hmin (some (j,1))
    rw [start_ps_nnls_gradient,start_ps_nnls_gradient] at h
    exact not_lt_of_ge h ((start_ps_unique_nnls_entering k j).2 i hne)
  have hchoice : o (weightedPoint (nnlsColumns k) (startPSIndices k j) (startPSNNLSWeights k j)-Lift.target)=
      wolfeVertices k (some i) := by
    rw [← startPSAnchorPoint_eq,hie]
    exact wolfe_start_ps_next_r k j ho
  have h := Anchor.major_forward (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k)
    (anchorRadius_eq k) (anchor_projection_bound k) (startPSNNLSWeights_projection k j)
    (fun i _ => startPSNNLSWeights_pos k j i) i hi hneg hmin hcorr hchoice
  rw [hlen,← startPSAnchorPoint_eq,start_pair_nnls_output_point k j U hU,Lift.spanPoint_sub_target] at h
  change WolfeMajorCycle o (maintainedSet (wolfeVertices k) (Anchor.support (startPSIndices k j)))
    (startPSAnchorPoint k j) (maintainedSet (wolfeVertices k) (Anchor.support (startPairIndices k j)))
    (startPairAnchorPoint k j) 2 at h
  rwa [startPSAnchor_set,startPairAnchor_set] at h

/-- Every actual Wolfe realization of this cycle has the same terminal
pair, point and two-projection count. -/
theorem wolfe_start_ps_major_unique (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o)
    {C : Set (EuclideanSpace ℝ (Option (Coord k)))} {y : EuclideanSpace ℝ (Option (Coord k))} {n : ℕ}
    (run : WolfeMajorCycle o {wolfeVertices k none,startVertex k j 0,startVertex k j 2} (startPSAnchorPoint k j) C y n) :
    C={wolfeVertices k none,startVertex k j 1,startVertex k j 2} ∧ y=startPairAnchorPoint k j ∧ n=2 := by
  rw [← startPSAnchor_set,startPSAnchorPoint_eq] at run
  obtain ⟨B,U,path,hstep,hlen,hC,hy⟩ := Anchor.major_pullback (nnlsColumns_independent k)
    (anchorCoefficientBound_nonneg k) (anchorRadius_eq k) (anchor_projection_bound k) ho
    (startPSNNLSWeights_projection k j) run
  obtain ⟨hB,hn⟩ := (start_ps_nnls_major k j).2 B U path hstep
  have hU := hstep.output_projection.1
  rw [hB] at hU hy hC
  rw [start_pair_nnls_output_point k j U hU,Lift.spanPoint_sub_target] at hy
  exact ⟨by rw [hC];exact startPairAnchor_set k j,hy,hlen.symm.trans hn⟩

/-- Strict global oracle uniqueness at the anchored p/s point. -/
theorem wolfe_start_ps_strict (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1) (startPSAnchorPoint k j)<‖startPSAnchorPoint k j‖^2 ∧
    ∀ i : Option (Coord k),i≠some (some (j,1)) →
      inner ℝ (startVertex k j 1) (startPSAnchorPoint k j)<
        inner ℝ (wolfeVertices k i) (startPSAnchorPoint k j) := by
  have hw := startPSNNLSWeights_projection k j
  have hg := start_ps_unique_nnls_entering k j
  have hp := Anchor.vertex_price hw (anchorRadius k) (some (j,1))
  rw [← startPSAnchorPoint_eq,start_ps_nnls_gradient] at hp
  change inner ℝ (startVertex k j 1) (startPSAnchorPoint k j)-‖startPSAnchorPoint k j‖^2=_ at hp
  have hneg := mul_neg_of_pos_of_neg (anchorRadius_pos k) hg.1
  refine ⟨by linarith,?_⟩
  intro i hi
  cases i with
  | none =>
    have ha := Anchor.anchor_price hw
    rw [← startPSAnchorPoint_eq] at ha
    change inner ℝ (wolfeVertices k none) (startPSAnchorPoint k j)=_ at ha
    linarith
  | some i =>
    have hpi := Anchor.vertex_price hw (anchorRadius k) i
    rw [← startPSAnchorPoint_eq,start_ps_nnls_gradient] at hpi
    change inner ℝ (wolfeVertices k (some i)) (startPSAnchorPoint k j)-‖startPSAnchorPoint k j‖^2=_ at hpi
    have hh := mul_lt_mul_of_pos_left (hg.2 i (fun he => hi (congrArg some he))) (anchorRadius_pos k)
    linarith

end
end SPLP.Simplex
