/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterDeletionMeasurements

namespace SPLP.Counter
noncomputable section

theorem initial_warm_observation_bound {b m B : ℕ} (hm : m < 2^b) (hB : 1 ≤ B)
    (ha : ∀ i, ScalarBitBound B (activeWeights 3 b m i))
    (hy : ∀ r, ScalarBitBound B (closedPoint 3 b m r)) {x : ℝ}
    (hx : WarmObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) x) :
    ScalarBitBound B x := by
  apply hx.bound
  · rintro (_ | i) _
    · exact ScalarBitBound.zero hB
    · exact ha i
  · intro r
    have heq : weightedPoint (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) =
        closedPoint 3 b m := warmWeights_combination (c := 3) (by norm_num) hm
    rw [heq]
    exact hy r

/-- Every observation along every legal minor execution is bounded. The
two-projection theorem excludes further unaccounted stages after deletion. -/
theorem minor_observation_bound {b m B : ℕ} (hm : m < 2^b) (hB : 1 ≤ B)
    (ha : ∀ i, ScalarBitBound B (activeWeights 3 b m i))
    (hy : ∀ r, ScalarBitBound B (closedPoint 3 b m r))
    (hp : ProjectionBitBound b m B) (hout : CompletedMeasurementBound b (m+1) B)
    (hr : RatioMeasurementBound b m B) (hw : WarmCorrectionMeasurementBound b m B)
    {A : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ} {x : ℝ}
    (obs : MinorObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n x) :
    ScalarBitBound B x := by
  cases obs with
  | warm _ hx => exact initial_warm_observation_bound hm hB ha hy hx
  | accept hz _ hx => exact hx.bound (firstProjection_measurements hm hp hz)
  | delete hz hbad hs _ _ hx =>
    rcases hx with hx | hx
    · exact hx.bound (firstProjection_measurements hm hp hz)
    · exact correction_observation_bound hm hr hw hz hbad hs hx
  | later hz hbad hs hd hn hx =>
    rename_i z θ D n
    have run := MinorCorrection.delete hz hbad hs hd hn
    have hcount := ((counter_minor_cycle (c := 3) (by norm_num) hm).2 _ _ _ run).2.1
    have hnpos := hn.projection_count.1
    have hn1 : n = 1 := by omega
    rw [hn1] at hx
    rcases hx.one with hfirst | hlast
    · exact correction_observation_bound hm hr hw hz hbad hs
        (Or.inr (Or.inr (hfirst.before_deletion hd)))
    · exact hlast.bound (outputProjection_measurements hm hout run)

theorem minor_observations8 {m : ℕ} (hm : m < 2^7)
    {A : Finset (CycleIndex 7 m)} {u : CycleIndex 7 m → ℝ} {n : ℕ} {x : ℝ}
    (obs : MinorObservation (enlargedVertices 3 7 m) Finset.univ (warmWeights 3 7 m) A u n x) :
    ScalarBitBound 105 x := by
  have h := accepted_measurements8 hm
  exact minor_observation_bound hm (by decide)
    (fun i => ScalarBitBound.mono (h.1 i) (by decide))
    (fun r => ScalarBitBound.mono (h.2.1 r) (by decide))
    (projected_measurements8 hm) (completed_measurements8 (by omega))
    (ratio_measurements8 hm) (warm_correction_measurements8 hm) obs

theorem minor_observations12 {m : ℕ} (hm : m < 2^11)
    {A : Finset (CycleIndex 11 m)} {u : CycleIndex 11 m → ℝ} {n : ℕ} {x : ℝ}
    (obs : MinorObservation (enlargedVertices 3 11 m) Finset.univ (warmWeights 3 11 m) A u n x) :
    ScalarBitBound 241 x := by
  have h := accepted_measurements12 hm
  exact minor_observation_bound hm (by decide)
    (fun i => ScalarBitBound.mono (h.1 i) (by decide))
    (fun r => ScalarBitBound.mono (h.2.1 r) (by decide))
    (projected_measurements12 hm) (completed_measurements12 (by omega))
    (ratio_measurements12 hm) (warm_correction_measurements12 hm) obs

/-- An active zero forces a deletion, so the selected ratio is observed in
every legal execution, not only in a specially chosen witness execution. -/
theorem selected_ratio_observed {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hν : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val)
    {A : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n) :
    MinorObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) A u n
      (correctionRatio 3 b m ν.val) := by
  cases run with
  | accept hz hpos =>
    have heq := projectedWeights_projection_unique (c := 3) (by norm_num) hm hz
    have h := hpos (some (some ν)) (Finset.mem_univ _)
    rw [heq] at h
    have hneg : projectedWeights 3 b m (some (some ν)) < 0 := by
      simpa only [projectedWeights, projectedCorralCoefficient, if_neg hν] using
        projectedZero_neg (c := 3) (by norm_num) hm ν.property hν
    linarith
  | delete hz hb hs hd hn =>
    have heq := projectedWeights_projection_unique (c := 3) (by norm_num) hm hz
    have hθ := hs.unique (counter_maximalStep (c := 3) (by norm_num) hm ν hν hmax)
      (fun i _ => congrFun heq i)
    exact MinorObservation.delete hz hb hs hd hn (Or.inr (Or.inl hθ.symm))

end
end SPLP.Counter
