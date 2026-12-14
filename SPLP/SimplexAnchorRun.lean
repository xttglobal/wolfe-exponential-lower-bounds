/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorRunPullback
import SPLP.SimplexAnchorGeometry
import SPLP.SimplexNNLSTheorem
import SPLP.VertexLinopt

namespace SPLP.Simplex
noncomputable section

/-- An actual unweighted linopt oracle on the literal anchored simplex. -/
def wolfeOracle (k : ℕ) := vertexLinopt (wolfeVertices k)

theorem wolfeOracle_spec (k : ℕ) : IsVertexLinopt (wolfeVertices k) (wolfeOracle k) :=
  vertexLinopt_spec (wolfeVertices k)

/-- Transfer arbitrary finite prefixes without assuming termination or
extendability to a completed run. All coefficients are obtained from the
executed major cycles, and every per-cycle projection count is preserved. -/
theorem anchor_prefix_pullback (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) :
    ∃ (S : ℕ → Finset (Coord k)) (W : ℕ → Coord k → ℝ) (P : ℕ → List (Finset (Coord k))),
      S 0 = ∅ ∧ W 0 = 0 ∧
      (∀ m < N, NNLSMajorStep (nnlsColumns k) Lift.target (S m) (W m) (S (m+1)) (W (m+1)) (P m)) ∧
      (∀ m ≤ N, LeastSquaresProjectionOn (nnlsColumns k) Lift.target (S m) (W m) ∧
        (∀ i ∈ S m, 0 < W m i) ∧
        run.corral m = maintainedSet (wolfeVertices k) (Anchor.support (S m)) ∧
        run.point m = weightedPoint (nnlsColumns k) (S m) (W m)-Lift.target) ∧
      (∀ m < N, run.minorCount m = (P m).length) :=
  Anchor.run_prefix (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
    (anchor_projection_bound k) horacle run N le_rfl

theorem anchor_prefix_retained (k : ℕ)
    {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfePrefix oracle (wolfeVertices k none) N) (m : ℕ) (hm : m ≤ N) :
    wolfeVertices k none ∈ run.corral m := by
  obtain ⟨S,W,P,_,_,_,hs,_⟩ := anchor_prefix_pullback k horacle run
  rw [(hs m hm).2.2.1]
  exact ⟨none,Anchor.none_mem _,rfl⟩

/-- Every completed actual Wolfe run on the printed simplex is an NNLS
run of the same duration, including all completed corrals and minor counts. -/
theorem anchor_run_pullback (k : ℕ) {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) :
    ∃ nnls : NNLSRun (nnlsColumns k) Lift.target N,
      (∀ m ≤ N, run.point m = weightedPoint (nnlsColumns k) (nnls.support m) (nnls.weights m)-Lift.target) ∧
      (∀ m ≤ N, run.corral m = maintainedSet (wolfeVertices k) (Anchor.support (nnls.support m))) ∧
      (∀ m < N, run.minorCount m = (nnls.minorPath m).length) :=
  Anchor.run_pullback (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
    (anchor_projection_bound k) horacle run

/-- Every actual complete NNLS run gives a Wolfe run for every valid
linopt oracle. Its unique entering choices force agreement with the oracle. -/
theorem anchor_run_forward (k : ℕ) {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : NNLSRun (nnlsColumns k) Lift.target N) :
    ∃ wolfe : WolfeRun oracle (wolfeVertices k none) N,
      (∀ m, wolfe.point m = weightedPoint (nnlsColumns k) (run.support m) (run.weights m)-Lift.target) ∧
      (∀ m, wolfe.corral m = maintainedSet (wolfeVertices k) (Anchor.support (run.support m))) ∧
      (∀ m, wolfe.minorCount m = (run.minorPath m).length) :=
  Anchor.run_forward (nnlsColumns_independent k) (anchorCoefficientBound_nonneg k) (anchorRadius_eq k)
    (anchor_projection_bound k) horacle run (nnls_run_unique_entering k run)

theorem anchor_always_retained (k : ℕ) {oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (horacle : IsVertexLinopt (wolfeVertices k) oracle) {N : ℕ}
    (run : WolfeRun oracle (wolfeVertices k none) N) (m : ℕ) (hm : m ≤ N) :
    wolfeVertices k none ∈ run.corral m := by
  obtain ⟨nnls,_,hC,_⟩ := anchor_run_pullback k horacle run
  rw [hC m hm]
  exact ⟨none,Anchor.none_mem _,rfl⟩

/-- The anchor lemma: initialization, anchor retention, and full
bidirectional transfer under actual linopt, with one major cycle on either
side and the same number of minor projections in every corresponding cycle. -/
theorem anchor_transfer (k : ℕ) :
    (∀ i : Option (Coord k), i ≠ none → ‖wolfeVertices k none‖ < ‖wolfeVertices k i‖) ∧
    ∀ oracle : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k)),
      IsVertexLinopt (wolfeVertices k) oracle →
      (∀ N (run : WolfeRun oracle (wolfeVertices k none) N),
        (∀ m ≤ N, wolfeVertices k none ∈ run.corral m) ∧
        ∃ nnls : NNLSRun (nnlsColumns k) Lift.target N,
          (∀ m ≤ N, run.point m = weightedPoint (nnlsColumns k) (nnls.support m) (nnls.weights m)-Lift.target) ∧
          (∀ m ≤ N, run.corral m = maintainedSet (wolfeVertices k) (Anchor.support (nnls.support m))) ∧
          (∀ m < N, run.minorCount m = (nnls.minorPath m).length)) ∧
      (∀ N (run : NNLSRun (nnlsColumns k) Lift.target N),
        ∃ wolfe : WolfeRun oracle (wolfeVertices k none) N,
          (∀ m, wolfe.point m = weightedPoint (nnlsColumns k) (run.support m) (run.weights m)-Lift.target) ∧
          (∀ m, wolfe.corral m = maintainedSet (wolfeVertices k) (Anchor.support (run.support m))) ∧
          (∀ m, wolfe.minorCount m = (run.minorPath m).length)) := by
  refine ⟨wolfe_anchor_unique_initial k,?_⟩
  intro oracle horacle
  exact ⟨fun N run => ⟨anchor_always_retained k horacle run,anchor_run_pullback k horacle run⟩,
    fun N run => anchor_run_forward k horacle run⟩

end
end SPLP.Simplex
