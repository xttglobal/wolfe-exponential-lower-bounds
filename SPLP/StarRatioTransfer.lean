/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarPathTransfer
import SPLP.StarRatio

namespace SPLP
noncomputable section

/-- The actual Wolfe ratio, and its minimizers over nonpositive projected
coefficients. The concrete counter proves every such warm coefficient positive. -/
def wolfeRatio {κ : Type} (w z : κ → ℝ) (i : κ) : ℝ := w i / (w i - z i)

def ratioMinimizers {κ : Type} (w z : κ → ℝ) : Set κ :=
  {i | z i ≤ 0 ∧ ∀ j, z j ≤ 0 → wolfeRatio w z i ≤ wolfeRatio w z j}

namespace Star
open Counter

theorem cycleProjection_nonpos_iff {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : CycleIndex b m) : cycleProjection c b m i ≤ 0 ↔ projectedWeights c b m i ≤ 0 := by
  by_cases hi : i = some none
  · subst i
    have hp : 0 < projectedWeights c b m (some none) :=
      sub_pos.mpr (projectionScale_lt_one hc hm)
    simp only [not_le_of_gt (cycleProjection_start_pos hc hm), not_le_of_gt hp]
  · change transformedWeights _ _ _ _ ≤ 0 ↔ _
    rw [transformedWeights_away _ _ _ hi]
    have hs := factor_pos (enlarged_projection_data hc hm).2
    constructor
    · intro h
      nlinarith
    · exact mul_nonpos_of_nonneg_of_nonpos hs.le

theorem ratio_candidate_data {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {i : CycleIndex b m} (hi : projectedWeights c b m i ≤ 0) :
    i ≠ some none ∧ 0 < warmWeights c b m i := by
  obtain ⟨j, rfl, _⟩ := (projectedWeights_nonpos_iff hc hm i).mp hi
  exact ⟨by simp, activeWeights_pos hc hm (some j)⟩

/-- The complete preorder on all actual ratio candidates is unchanged. -/
theorem cycle_ratio_le_iff {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {i j : CycleIndex b m} (hi : projectedWeights c b m i ≤ 0)
    (hj : projectedWeights c b m j ≤ 0) :
    wolfeRatio (cycleWarm c b m) (cycleProjection c b m) i ≤
        wolfeRatio (cycleWarm c b m) (cycleProjection c b m) j ↔
      wolfeRatio (warmWeights c b m) (projectedWeights c b m) i ≤
        wolfeRatio (warmWeights c b m) (projectedWeights c b m) j := by
  obtain ⟨hia, hwi⟩ := ratio_candidate_data hc hm hi
  obtain ⟨hja, hwj⟩ := ratio_candidate_data hc hm hj
  simp only [wolfeRatio, cycleWarm, cycleProjection,
    transformedWeights_away _ _ _ hia, transformedWeights_away _ _ _ hja]
  exact scaled_ratio_le_iff (factor_pos (counter_projection_data hc hm.le).2)
    (factor_pos (enlarged_projection_data hc hm).2) hwi hwj hi hj

theorem cycle_ratio_eq_iff {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {i j : CycleIndex b m} (hi : projectedWeights c b m i ≤ 0)
    (hj : projectedWeights c b m j ≤ 0) :
    wolfeRatio (cycleWarm c b m) (cycleProjection c b m) i =
        wolfeRatio (cycleWarm c b m) (cycleProjection c b m) j ↔
      wolfeRatio (warmWeights c b m) (projectedWeights c b m) i =
        wolfeRatio (warmWeights c b m) (projectedWeights c b m) j := by
  rw [le_antisymm_iff, cycle_ratio_le_iff hc hm hi hj, cycle_ratio_le_iff hc hm hj hi,
    le_antisymm_iff]

theorem cycle_ratio_minimizers {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ratioMinimizers (cycleWarm c b m) (cycleProjection c b m) =
      ratioMinimizers (warmWeights c b m) (projectedWeights c b m) := by
  ext i
  simp only [ratioMinimizers, Set.mem_setOf_eq, cycleProjection_nonpos_iff hc hm]
  constructor
  · rintro ⟨hi, hmin⟩
    exact ⟨hi, fun j hj => (cycle_ratio_le_iff hc hm hi hj).mp (hmin j hj)⟩
  · rintro ⟨hi, hmin⟩
    exact ⟨hi, fun j hj => (cycle_ratio_le_iff hc hm hi hj).mpr (hmin j hj)⟩

/-- These are assertions about any actual affine projections, rather than
only about the explicit formulas: uniqueness identifies their coefficients. -/
theorem projected_ratio_transfer {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {z₀ z₁ : CycleIndex b m → ℝ}
    (hz₀ : AffineProjectionOn (enlargedVertices c b m) Finset.univ z₀)
    (hz₁ : AffineProjectionOn (cycleVertices c b m) Finset.univ z₁) :
    (∀ i, z₁ i ≤ 0 ↔ z₀ i ≤ 0) ∧
    ratioMinimizers (cycleWarm c b m) z₁ = ratioMinimizers (warmWeights c b m) z₀ ∧
    (∀ i j, z₀ i ≤ 0 → z₀ j ≤ 0 →
      (wolfeRatio (cycleWarm c b m) z₁ i ≤ wolfeRatio (cycleWarm c b m) z₁ j ↔
        wolfeRatio (warmWeights c b m) z₀ i ≤ wolfeRatio (warmWeights c b m) z₀ j) ∧
      (wolfeRatio (cycleWarm c b m) z₁ i = wolfeRatio (cycleWarm c b m) z₁ j ↔
        wolfeRatio (warmWeights c b m) z₀ i = wolfeRatio (warmWeights c b m) z₀ j)) := by
  rw [projectedWeights_projection_unique hc hm hz₀, cycleProjection_unique hc hm hz₁]
  exact ⟨cycleProjection_nonpos_iff hc hm, cycle_ratio_minimizers hc hm,
    fun _ _ hi hj => ⟨cycle_ratio_le_iff hc hm hi hj, cycle_ratio_eq_iff hc hm hi hj⟩⟩

end Star
end
end SPLP
