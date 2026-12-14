/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAcquisitionTime
import SPLP.AnchorAcquiredRetention

namespace SPLP.Simplex
noncomputable section

/-- After the proved acquisition, every later completed state
of an arbitrary actual level-start prefix has the anchor and an NNLS certificate. -/
theorem wolfe_level_states_after_acquisition (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (m : ℕ) (hmA : startAcquisitionCycles t≤m) (hm : m≤N) :
    ∃ B u, LeastSquaresProjectionOn (nnlsColumns k) Lift.target B u ∧ (∀ i ∈ B,0<u i) ∧
      run.corral m=maintainedSet (wolfeVertices k) (Anchor.support B) ∧
      run.point m=weightedPoint (nnlsColumns k) B u-Lift.target := by
  obtain ⟨hC,hy⟩ := wolfe_level_acquisition k j t ho run (by omega)
  rw [← startPairAnchor_set] at hC
  have hy' : run.point (startAcquisitionCycles t)=weightedPoint (nnlsColumns k) (startPairIndices k j) (startPairNNLSWeights k j)-Lift.target := by
    rw [hy,startPairNNLSWeights_point,Lift.spanPoint_sub_target]
    rfl
  exact Anchor.prefix_state_from (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k)
    (anchorRadius_eq k) (anchor_projection_bound k) ho run (startPairNNLSWeights_projection k j)
    (fun i _ => startPairNNLSWeights_pos k j i) hC hy' m hmA hm

theorem wolfe_level_anchor_retained (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (m : ℕ) (hmA : startAcquisitionCycles t≤m) (hm : m≤N) :
    wolfeVertices k none ∈ run.corral m := by
  obtain ⟨B,u,_,_,hC,_⟩ := wolfe_level_states_after_acquisition k j t ho run m hmA hm
  rw [hC]
  exact ⟨none,Anchor.none_mem _,rfl⟩

/-- During every subsequent actual correction, each intermediate support
contains the anchor. The given fixed-label path may be any legal one. -/
theorem wolfe_level_minor_anchor_retained (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (m : ℕ) (hmA : startAcquisitionCycles t≤m) (hm : m<N) :
    ∃ A w i, LeastSquaresProjectionOn (nnlsColumns k) Lift.target A w ∧
      run.corral m=maintainedSet (wolfeVertices k) (Anchor.support A) ∧
      run.point m=weightedPoint (nnlsColumns k) A w-Lift.target ∧ i∉A ∧
      o (run.point m)=wolfeVertices k (some i) ∧
      ∀ Y U path, CorrectionPath (AffineProjectionOn (wolfeVertices k))
        (Anchor.support (insert i A)) (Anchor.weights (anchorRadius k) (insert i A) (Function.update w i 0)) Y U path →
        none ∈ Y ∧ ∀ X ∈ path, none ∈ X := by
  obtain ⟨A,w,hw,_,hC,hy⟩ := wolfe_level_states_after_acquisition k j t ho run m hmA hm.le
  obtain ⟨i,hi⟩ := (ho (run.point m)).1
  have himp := (run.step m hm).1
  rw [← hi,hy] at himp
  cases i with
  | none => exact (not_lt_of_ge (Anchor.anchor_price hw).ge himp).elim
  | some i =>
    have hn : i∉A := by
      intro hiA
      have hgrad := Anchor.normal_on hw i hiA
      have hp := Anchor.vertex_price hw (anchorRadius k) i
      change nnlsGradient (nnlsColumns k) Lift.target A w i=0 at hgrad
      rw [hgrad,mul_zero] at hp
      exact (not_lt_of_ge (sub_eq_zero.mp hp).ge) himp
    refine ⟨A,w,i,hw,hC,hy,hn,hi.symm,?_⟩
    intro Y U path hpath
    exact Anchor.correction_anchor_retained (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
      (anchor_projection_bound k) hpath
      (Anchor.insert_bound (anchorCoefficientBound_nonneg k) (anchor_projection_bound k A w hw) i)

end
end SPLP.Simplex
