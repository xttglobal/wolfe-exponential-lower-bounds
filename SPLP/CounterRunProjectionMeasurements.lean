/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCompletedMeasurements

namespace SPLP.Counter
noncomputable section

theorem firstProjection_measurements {b m B : ℕ} (hm : m < 2^b)
    (h : ProjectionBitBound b m B) {z : CycleIndex b m → ℝ}
    (hz : AffineProjectionOn (enlargedVertices 3 b m) Finset.univ z) :
    ProjectionMeasurementBound (enlargedVertices 3 b m) Finset.univ z B := by
  rw [projectedWeights_projection_unique (by norm_num) hm hz]
  have heq : weightedPoint (enlargedVertices 3 b m) Finset.univ (projectedWeights 3 b m) =
      projectedPoint 3 b m := projectedWeights_combination (by norm_num) hm
  refine ⟨fun i _ => h.1 i, ?_, ?_⟩
  · rw [heq]
    exact ⟨h.2.1,h.2.2.1⟩
  · intro i _
    rw [heq]
    exact h.2.2.2 i

/-- The final affine projection of every legal minor execution, including
the second projection after deletion, inherits the next-state bounds. -/
theorem outputProjection_measurements {b m B : ℕ} (hm : m < 2^b)
    (h : CompletedMeasurementBound b (m+1) B)
    {A : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n) :
    ProjectionMeasurementBound (enlargedVertices 3 b m) A u B := by
  obtain ⟨_,_,hA,hy⟩ := (counter_minor_cycle (c := 3) (by norm_num) hm).2 A u n run
  exact h.projection (enlarged_affineIndependent (by norm_num) hm) hA
    run.output_projection.1.1 hy

theorem all_cycle_projections8 {m : ℕ} (hm : m < 2^7) :
    (∀ z, AffineProjectionOn (enlargedVertices 3 7 m) Finset.univ z →
      ProjectionMeasurementBound (enlargedVertices 3 7 m) Finset.univ z 105) ∧
    (∀ A u n, MinorCorrection (enlargedVertices 3 7 m) Finset.univ (warmWeights 3 7 m) A u n →
      ProjectionMeasurementBound (enlargedVertices 3 7 m) A u 105) := by
  exact ⟨fun _ hz => firstProjection_measurements hm (projected_measurements8 hm) hz,
    fun _ _ _ run => outputProjection_measurements hm (completed_measurements8 (by omega)) run⟩

theorem all_cycle_projections12 {m : ℕ} (hm : m < 2^11) :
    (∀ z, AffineProjectionOn (enlargedVertices 3 11 m) Finset.univ z →
      ProjectionMeasurementBound (enlargedVertices 3 11 m) Finset.univ z 241) ∧
    (∀ A u n, MinorCorrection (enlargedVertices 3 11 m) Finset.univ (warmWeights 3 11 m) A u n →
      ProjectionMeasurementBound (enlargedVertices 3 11 m) A u 241) := by
  exact ⟨fun _ hz => firstProjection_measurements hm (projected_measurements12 hm) hz,
    fun _ _ _ run => outputProjection_measurements hm (completed_measurements12 (by omega)) run⟩

/-- The accepted measurements refer to actual run points and corrals,
with no assumed agreement with the explicit counter trajectory. -/
theorem wolfeRun_completed_measurements {b N B : ℕ}
    (h : ∀ m ≤ 2^b, CompletedMeasurementBound b m B)
    (run : WolfeRun (boxOracle 3 b) (vertex (widths 3 b) ∅) N) {m : ℕ} (hm : m ≤ N) :
    PointMeasurementBound (run.point m) B ∧
    (∀ v ∈ run.corral m, ScalarBitBound B (inner ℝ v (run.point m))) ∧
    ScalarBitBound B (inner ℝ (boxOracle 3 b (run.point m)) (run.point m)) ∧
    ScalarBitBound B (‖run.point m‖^2-inner ℝ (boxOracle 3 b (run.point m)) (run.point m)) := by
  have hN := wolfeRun_length (c := 3) (by norm_num) run
  have hp := wolfeRun_prefix (c := 3) (by norm_num) run m hm (by omega)
  rw [hp.1,hp.2]
  have hc := h m (by omega)
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.2.1⟩

end
end SPLP.Counter
