/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterMajorObservations

namespace SPLP.Counter
noncomputable section

theorem completed_observation_bound {b m B : ℕ} (hm : m ≤ 2^b)
    (h : CompletedMeasurementBound b m B) {x : ℝ}
    (hx : CompletedObservation (boxOracle 3 b) (vertex (widths 3 b) ∅)
      (corralSet 3 b m) (closedPoint 3 b m) x) : ScalarBitBound B x := by
  cases hx with
  | coordinate r => exact h.1.1 r
  | norm => exact h.1.2
  | corralInner v hv => exact h.2.1 v hv
  | oracleInner => exact h.2.2.1
  | columnInner =>
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [closedPoint_oracle (c := 3) (by norm_num) hlt,← supportColumn_eq_sub]
      exact h.2.2.2.1
    · have hz : ScalarBitBound B 0 := by simpa using h.1.2
      simpa using hz
  | gap => exact h.2.2.2.2.1
  | coefficient p A w hp hr hs hy i hi => exact h.2.2.2.2.2 p A w hp hr hs hy i hi

theorem run_observation_bound {b N B : ℕ}
    (hc : ∀ m ≤ 2^b, CompletedMeasurementBound b m B)
    (hmajor : ∀ {m n : ℕ}, m < 2^b →
      ∀ {C' : Set (EuclideanSpace ℝ (Fin (b+1)))} {y' : EuclideanSpace ℝ (Fin (b+1))} {x : ℝ},
      MajorObservation (boxOracle 3 b) (corralSet 3 b m) (closedPoint 3 b m) C' y' n x →
        ScalarBitBound B x)
    (run : WolfeRun (boxOracle 3 b) (vertex (widths 3 b) ∅) N) {x : ℝ}
    (hx : RunObservation run x) : ScalarBitBound B x := by
  have hN := wolfeRun_length (c := 3) (by norm_num) run
  rcases hx with ⟨m,hm,ho⟩ | ⟨m,hm,ho⟩
  · have hmt : m ≤ 2^b := by omega
    have hp := wolfeRun_prefix (c := 3) (by norm_num) run m hm hmt
    rw [hp.1,hp.2] at ho
    exact completed_observation_bound hmt (hc m hmt) ho
  · have hmt : m < 2^b := by omega
    have hp := wolfeRun_prefix (c := 3) (by norm_num) run m hm.le hmt.le
    rw [hp.1,hp.2] at ho
    exact hmajor hmt ho

theorem run_observations8 {N : ℕ}
    (run : WolfeRun (boxOracle 3 7) (vertex (widths 3 7) ∅) N) {x : ℝ}
    (hx : RunObservation run x) : ScalarBitBound 105 x :=
  run_observation_bound (fun _ hm => completed_measurements8 hm)
    (by intro m n hm C' y' x ho; exact major_observation8_bound hm ho) run hx

theorem run_observations12 {N : ℕ}
    (run : WolfeRun (boxOracle 3 11) (vertex (widths 3 11) ∅) N) {x : ℝ}
    (hx : RunObservation run x) : ScalarBitBound 241 x :=
  run_observation_bound (fun _ hm => completed_measurements12 hm)
    (by intro m n hm C' y' x ho; exact major_observation12_bound hm ho) run hx

/-- Selected-ratio attainment uses the given completed run's actual major
step and exact minor count. No separate schedule is substituted. -/
theorem selected_ratio_run_observed {b N m : ℕ}
    (run : WolfeRun (boxOracle 3 b) (vertex (widths 3 b) ∅) N) (hm : m < N)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hν : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) :
    RunObservation run (correctionRatio 3 b m ν.val) := by
  have hN := wolfeRun_length (c := 3) (by norm_num) run
  have hmt : m < 2^b := by omega
  have hp := wolfeRun_prefix (c := 3) (by norm_num) run m hm.le hmt.le
  have hs := run.step m hm
  rw [hp.1,hp.2] at hs
  obtain ⟨A,u,hn,hC,hy⟩ := counter_major_reindexed (c := 3) (by norm_num) hmt hs
  have ho := selected_ratio_observed hmt ν hν hmax hn
  have hmajor := canonical_minor_major_observation hmt ho hC hy
  refine Or.inr ⟨m,hm,?_⟩
  rw [hp.1,hp.2]
  exact hmajor

end
end SPLP.Counter
