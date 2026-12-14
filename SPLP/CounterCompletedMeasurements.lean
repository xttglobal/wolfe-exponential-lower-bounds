/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MeasurementBits

namespace SPLP.Counter
noncomputable section

/-- A bound on all actual accepted-state quantities, independent of how
the corral vertices are labeled. This includes the terminal state. -/
def CompletedMeasurementBound (b m B : ℕ) : Prop :=
  PointMeasurementBound (closedPoint 3 b m) B ∧
  (∀ v ∈ corralSet 3 b m, ScalarBitBound B (inner ℝ v (closedPoint 3 b m))) ∧
  ScalarBitBound B (inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m)) ∧
  ScalarBitBound B (inner ℝ (supportColumn 3 b (entering b m)) (closedPoint 3 b m)) ∧
  ScalarBitBound B (‖closedPoint 3 b m‖^2-
    inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m)) ∧
  (∀ {ι : Type} (p : ι → EuclideanSpace ℝ (Fin (b+1))) (A : Finset ι) (w : ι → ℝ),
    AffineIndependent ℝ p → maintainedSet p A = corralSet 3 b m →
    (∑ i ∈ A, w i = 1) → weightedPoint p A w = closedPoint 3 b m →
    ∀ i ∈ A, ScalarBitBound B (w i))

theorem completedMeasurementBound_of_accepted {b m B C : ℕ} (hm : m < 2^b)
    (h : AcceptedBitBound b m B) (hBC : B ≤ C) : CompletedMeasurementBound b m C := by
  refine ⟨⟨fun r => ScalarBitBound.mono (h.2.1 r) hBC,
    ScalarBitBound.mono h.2.2.1 hBC⟩, ?_, ScalarBitBound.mono h.2.2.2.2.1 hBC,
    ScalarBitBound.mono h.2.2.2.2.2.1 hBC, ScalarBitBound.mono h.2.2.2.2.2.2 hBC, ?_⟩
  · intro v hv
    rw [corralSet, ← activeCorral_range 3 hm] at hv
    obtain ⟨i,rfl⟩ := hv
    exact ScalarBitBound.mono (h.2.2.2.1 i) hBC
  · intro ι p A w hp hr hs hy
    exact barycentric_property_on hp (activeCorral_affineIndependent (by norm_num) b m)
      (hr.trans (activeCorral_range 3 hm).symm) hs (activeWeights_sum 3 hm)
      (hy.trans (activeWeights_combination (c := 3) (by norm_num) hm).symm)
      (P := ScalarBitBound C) (fun i => ScalarBitBound.mono (h.1 i) hBC)

theorem completedMeasurementBound_of_terminal {b B C : ℕ}
    (h : TerminalBitBound b B) (hBC : B ≤ C) : CompletedMeasurementBound b (2^b) C := by
  refine ⟨⟨fun r => ScalarBitBound.mono (h.2.1 r) hBC,
    ScalarBitBound.mono h.2.2.1 hBC⟩, ?_, ScalarBitBound.mono (h.2.2.2.1 _) hBC,
    ScalarBitBound.mono (h.2.2.2.1 _) hBC, ScalarBitBound.mono h.2.2.2.2 hBC, ?_⟩
  · intro v _
    exact ScalarBitBound.mono (h.2.2.2.1 v) hBC
  · intro ι p A w hp hr hs hy
    exact barycentric_property_on hp (terminal_affineIndependent (c := 3) (by norm_num) b)
      (hr.trans (terminalCorral_range 3 b).symm) hs (terminalWeights_sum 3 b)
      (hy.trans (by simpa using (terminalWeights_combination (c := 3) (by norm_num) b).symm))
      (P := ScalarBitBound C) (fun i => ScalarBitBound.mono (h.1 i) hBC)

theorem completed_measurements8 {m : ℕ} (hm : m ≤ 2^7) : CompletedMeasurementBound 7 m 105 := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact completedMeasurementBound_of_accepted hlt (accepted_measurements8 hlt) (by decide)
  · exact completedMeasurementBound_of_terminal terminal_measurements8 (by decide)

theorem completed_measurements12 {m : ℕ} (hm : m ≤ 2^11) : CompletedMeasurementBound 11 m 241 := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact completedMeasurementBound_of_accepted hlt (accepted_measurements12 hlt) (by decide)
  · exact completedMeasurementBound_of_terminal terminal_measurements12 (by decide)

theorem CompletedMeasurementBound.projection {b m B : ℕ} (h : CompletedMeasurementBound b m B)
    {ι : Type} {p : ι → EuclideanSpace ℝ (Fin (b+1))} {A : Finset ι} {z : ι → ℝ}
    (hp : AffineIndependent ℝ p) (hr : maintainedSet p A = corralSet 3 b m)
    (hs : ∑ i ∈ A, z i = 1) (hy : weightedPoint p A z = closedPoint 3 b m) :
    ProjectionMeasurementBound p A z B := by
  refine ⟨h.2.2.2.2.2 p A z hp hr hs hy, ?_, ?_⟩
  · rw [hy]
    exact h.1
  · intro i hi
    rw [hy]
    exact h.2.1 (p i) (hr ▸ ⟨i,hi,rfl⟩)

end
end SPLP.Counter
