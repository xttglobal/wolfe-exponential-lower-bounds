/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCycleData

namespace SPLP.Star
noncomputable section
open Counter

def cycleStep (c : ℝ) (b m : ℕ) (ν : Fin (b + 1)) : ℝ :=
  scaledStep (factor (closedPoint c b m)) (factor (projectedPoint c b m))
    (correctionRatio c b m ν)

theorem cycleProjection_pivot_neg {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ Counter.ones b m) :
    cycleProjection c b m (some (some ν)) < 0 := by
  have hz : projectedWeights c b m (some (some ν)) < 0 := by
    simpa only [projectedWeights, projectedCorralCoefficient, if_neg hνB] using
      projectedZero_neg hc hm ν.property hνB
  change transformedWeights _ _ _ _ < 0
  rw [transformedWeights_away _ _ _ (by simp)]
  exact mul_neg_of_pos_of_neg (factor_pos (enlarged_projection_data hc hm).2) hz

/-- The exact star ratio parameter, with its full feasibility certificate and
the unique vanishing coefficient. The numeric parameter generally differs
from the box parameter, but the deleted index is identical. -/
theorem cycle_step_exact {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ Counter.ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ Counter.ones b m → j ≤ ν.val) :
    MaximalFeasibleStep Finset.univ (cycleWarm c b m) (cycleProjection c b m) (cycleStep c b m ν.val) ∧
    (∀ i, mixWeights (cycleWarm c b m) (cycleProjection c b m) (cycleStep c b m ν.val) i = 0 ↔
      i = some (some ν)) := by
  have h := correction_step_exact hc hm ν hνB hmax
  have hz : projectedWeights c b m (some (some ν)) < 0 := by
    simpa only [projectedWeights, projectedCorralCoefficient, if_neg hνB] using
      projectedZero_neg hc hm ν.property hνB
  have hs := scaled_correction_step (factor_pos (counter_projection_data hc hm.le).2)
    (factor_pos (enlarged_projection_data hc hm).2) h.1 Finset.univ
    (some none) (some (some ν)) (warmWeights c b m) (projectedWeights c b m)
    (Finset.mem_univ _) (by simp)
    (fun i _ => (h.2.1 _ h.1.1.le).mpr le_rfl i) (fun i _ => h.2.2.1 i)
    (activeWeights_pos hc hm (some ν)) hz (cycleWarm_start_pos hc hm) (cycleProjection_start_pos hc hm)
  exact ⟨hs.1, fun i => hs.2 i (Finset.mem_univ _)⟩

theorem cycle_allowedDeletion {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ Counter.ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ Counter.ones b m → j ≤ ν.val) :
    AllowedDeletion Finset.univ
      (mixWeights (cycleWarm c b m) (cycleProjection c b m) (cycleStep c b m ν.val))
      {some (some ν)} := by
  refine ⟨Finset.singleton_nonempty _, ?_, Or.inl (Finset.card_singleton _)⟩
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycle_step_exact hc hm ν hνB hmax).2 _ |>.mpr rfl⟩

end
end SPLP.Star
