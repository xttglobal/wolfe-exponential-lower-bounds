/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MinorObservations

namespace SPLP.Counter
noncomputable section

theorem active_zero_max_of_nonpositive {b m : ℕ} (hm : m < 2^b)
    (hbad : ∃ i : CycleIndex b m, projectedWeights 3 b m i ≤ 0) :
    ∃ ν : {j : Fin (b+1) // j ∈ corralIndices b m}, ν.val ∉ ones b m ∧
      ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val := by
  obtain ⟨i,hi⟩ := hbad
  obtain ⟨j,_,hj⟩ := (projectedWeights_nonpos_iff (c := 3) (by norm_num) hm i).mp hi
  let S := (corralIndices b m).filter (· ∉ ones b m)
  have hS : S.Nonempty := ⟨j.val,Finset.mem_filter.mpr ⟨j.property,hj⟩⟩
  have hν := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨⟨S.max' hS,hν.1⟩,hν.2,?_⟩
  intro r hr hrB
  exact Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr,hrB⟩)

/-- Every legal nonaccepting first projection has the actual selected ratio.
No pivot, tie-break or explicit counter formula is assumed by the caller. -/
theorem deletion_parameter_forced {b m : ℕ} (hm : m < 2^b)
    {z : CycleIndex b m → ℝ} {θ : ℝ}
    (hz : AffineProjectionOn (enlargedVertices 3 b m) Finset.univ z)
    (hbad : ∃ i ∈ (Finset.univ : Finset (CycleIndex b m)), z i ≤ 0)
    (hs : MaximalFeasibleStep Finset.univ (warmWeights 3 b m) z θ) :
    z = projectedWeights 3 b m ∧
    ∃ ν : {j : Fin (b+1) // j ∈ corralIndices b m}, ν.val ∉ ones b m ∧
      (∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) ∧ θ = correctionRatio 3 b m ν.val := by
  have heq := projectedWeights_projection_unique (c := 3) (by norm_num) hm hz
  subst z
  obtain ⟨ν,hν,hmax⟩ := active_zero_max_of_nonpositive hm (by
    obtain ⟨i,_,hi⟩ := hbad
    exact ⟨i,hi⟩)
  exact ⟨rfl,ν,hν,hmax,hs.unique (counter_maximalStep (c := 3) (by norm_num) hm ν hν hmax)
    (fun _ _ => rfl)⟩

def RatioMeasurementBound (b m B : ℕ) : Prop :=
  ∀ r ∈ corralIndices b m, r ∉ ones b m → ScalarBitBound B (correctionRatio 3 b m r)

def WarmCorrectionMeasurementBound (b m B : ℕ) : Prop :=
  ∀ (ν : {j : Fin (b+1) // j ∈ corralIndices b m}), ν.val ∉ ones b m →
    (∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) → CorrectedWarmBitBound b m ν.val B

theorem correction_observation_bound {b m B : ℕ} (hm : m < 2^b)
    (hr : RatioMeasurementBound b m B) (hw : WarmCorrectionMeasurementBound b m B)
    {z : CycleIndex b m → ℝ} {θ x : ℝ}
    (hz : AffineProjectionOn (enlargedVertices 3 b m) Finset.univ z)
    (hbad : ∃ i ∈ (Finset.univ : Finset (CycleIndex b m)), z i ≤ 0)
    (hs : MaximalFeasibleStep Finset.univ (warmWeights 3 b m) z θ)
    (hx : CorrectionObservation (enlargedVertices 3 b m) Finset.univ (warmWeights 3 b m) z θ x) :
    ScalarBitBound B x := by
  obtain ⟨rfl,ν,hν,hmax,rfl⟩ := deletion_parameter_forced hm hz hbad hs
  rcases hx with rfl | ⟨i,_,hi,_,rfl⟩ | hx
  · exact hr ν.val ν.property hν
  · obtain ⟨j,rfl,hj⟩ := (projectedWeights_nonpos_iff (c := 3) (by norm_num) hm i).mp hi
    rw [actual_correctionRatio _ _ _ _ hj]
    exact hr j.val j.property hj
  · have hc := hw ν hν hmax
    apply hx.bound (fun i _ => hc.1 i)
    intro r
    have heq : weightedPoint (enlargedVertices 3 b m) Finset.univ
        (mixWeights (warmWeights 3 b m) (projectedWeights 3 b m) (correctionRatio 3 b m ν.val)) =
        correctedPoint b m (correctionRatio 3 b m ν.val) :=
      correctedWeights_combination (c := 3) (by norm_num) hm _
    rw [heq]
    exact hc.2 r

theorem ratio_measurements8 {m : ℕ} (hm : m < 2^7) : RatioMeasurementBound 7 m 105 :=
  fun _ hr hb => RatioCertificate.actual_ratio8_component_bound hm hr hb

theorem ratio_measurements12 {m : ℕ} (hm : m < 2^11) : RatioMeasurementBound 11 m 241 :=
  fun _ hr hb => RatioCertificate.actual_ratio12_component_bound hm hr hb

theorem warm_correction_measurements8 {m : ℕ} (hm : m < 2^7) : WarmCorrectionMeasurementBound 7 m 105 := by
  intro ν hν hmax
  have h := corrected_warm_measurements8 hm ν hν hmax
  exact ⟨fun i => ScalarBitBound.mono (h.1 i) (by decide),
    fun r => ScalarBitBound.mono (h.2 r) (by decide)⟩

theorem warm_correction_measurements12 {m : ℕ} (hm : m < 2^11) : WarmCorrectionMeasurementBound 11 m 241 := by
  intro ν hν hmax
  have h := corrected_warm_measurements12 hm ν hν hmax
  exact ⟨fun i => ScalarBitBound.mono (h.1 i) (by decide),
    fun r => ScalarBitBound.mono (h.2 r) (by decide)⟩

end
end SPLP.Counter
