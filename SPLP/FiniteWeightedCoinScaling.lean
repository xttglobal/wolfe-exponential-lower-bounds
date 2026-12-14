/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteWeightedCoinTail

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weightedCoinSum_div (a : ι → ℝ) (M : ℝ) (w : ι → Bool) :
    weightedCoinSum (fun i => a i / M) w = weightedCoinSum a w / M := by
  unfold weightedCoinSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Scale the unit-weight estimate without changing its constant. -/
theorem weightedCoinSum_scaled_lower_tail {b M : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hM : 0 < M)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (haM : ∀ i, a i ≤ M) :
    mass b (fun w => weightedCoinSum a w < (b * ∑ i, a i) / 2) ≤
      Real.exp (-(b * ∑ i, a i) / (8 * M)) := by
  have hh := weightedCoinSum_lower_tail hb hb1 (fun i => a i / M)
    (fun i => div_nonneg (ha i) hM.le) (fun i => (div_le_one hM).mpr (haM i))
  have hs : (∑ i, a i / M) = (∑ i, a i) / M := (Finset.sum_div _ _ _).symm
  have ht : (b * ∑ i, a i / M) / 2 = ((b * ∑ i, a i) / 2) / M := by
    rw [hs]
    ring
  have he : -(b * ∑ i, a i / M) / 8 = -(b * ∑ i, a i) / (8 * M) := by
    rw [hs]
    ring
  have hm : mass b (fun w => weightedCoinSum (fun i => a i / M) w < (b * ∑ i, a i / M) / 2) =
      mass b (fun w => weightedCoinSum a w < (b * ∑ i, a i) / 2) := by
    apply mass_congr
    intro w
    rw [weightedCoinSum_div, ht, div_lt_div_iff_of_pos_right hM]
  rwa [hm, he] at hh

end
end SPLP.FiniteCoins
