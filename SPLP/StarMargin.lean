/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarWeights

/-! A shorter positivity proof than the original manuscript estimates:
every coordinate is at most the positive coefficient of the starting vertex,
and stationarity identifies the squared norm with the coordinate sum. -/

namespace SPLP.Star
noncomputable section
open Counter

variable {ι : Type} [Fintype ι]

/-- A coordinatewise certificate gives a uniform strict positivity margin. -/
theorem margin_of_coordinate_bound {y : EuclideanSpace ℝ ι} {a : ℝ}
    (hs : total y = ‖y‖ ^ 2) (ha : 0 < a) (hcoord : ∀ i, y i ≤ a) :
    a ≤ (Fintype.card ι + 1) * a - ‖y‖ ^ 2 ∧
    ‖y‖ ^ 2 < (Fintype.card ι + 1) * a := by
  have hsum : total y ≤ (Fintype.card ι : ℝ) * a := by
    unfold total
    calc
      (∑ i, y i) ≤ ∑ _ : ι, a := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = _ := by simp
  rw [hs] at hsum
  constructor <;> nlinarith

theorem start_eq_ones (c : ℝ) (b : ℕ) : vertex (widths c b) ∅ = (ones : EuclideanSpace ℝ (Fin (b + 1))) := by
  ext i
  simp [vertex, ones]

theorem closedPoint_total {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    total (closedPoint c b m) = ‖closedPoint c b m‖ ^ 2 := by
  have h := closedPoint_stationarity hc hm
  rwa [start_eq_ones, inner_ones] at h

theorem projectedPoint_total {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    total (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2 := by
  have h := projected_stationarity hc hm
  rwa [start_eq_ones, inner_ones] at h

theorem closedPoint_le_start_weight {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : Fin (b + 1)) : closedPoint c b m i ≤ activeWeights c b m none := by
  have ha := activeWeights_pos hc hm none
  have hL := (totalWeight_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)).1
  have hd : 1 ≤ widths c b i := by
    have hpow := pow_nonneg (show 0 ≤ c by linarith) (i.val + 1)
    dsimp [widths, width]
    linarith
  by_cases hp : i.val < prefixLength b m
  · rw [closedPoint_apply hm, if_pos hp]
    change 1 - widths c b i * totalWeight c (prefixLength b m) (bitSet b m) ≤
      1 - totalWeight c (prefixLength b m) (bitSet b m)
    nlinarith
  · by_cases hB : i ∈ Counter.ones b m
    · exact ((closedPoint_signs hc hm).2.1 i hB).le.trans ha.le
    · rw [(closedPoint_signs hc hm).2.2 i (by omega) hB]
      exact ha.le

theorem projectedPoint_le_start_weight {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : Fin (b + 1)) : projectedPoint c b m i ≤ projectedWeights c b m (some none) := by
  have ha : 0 < 1 - projectionScale c b m := sub_pos.mpr (projectionScale_lt_one hc hm)
  have hq := (prefixLength_bounds hm).1
  have hD := prefixWidth_pos (show 0 ≤ c by linarith) (show 0 < prefixLength b m by omega)
  have hQ := prefixWidthSq_pos (show 0 ≤ c by linarith) (show 0 < prefixLength b m by omega)
  have hscale : 0 ≤ projectionScale c b m := (div_pos hD hQ).le
  have hd : 1 ≤ widths c b i := by
    dsimp [widths, width]
    have := pow_nonneg (show 0 ≤ c by linarith) (i.val + 1)
    linarith
  change (if i.val < prefixLength b m then 1 - widths c b i * projectionScale c b m else 0) ≤
    1 - projectionScale c b m
  split_ifs <;> nlinarith

/-- The positivity margin, at every nonterminal corral including the
initial singleton. The bound is at least the positive starting coefficient. -/
theorem corral_margin {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    activeWeights c b m none ≤ (b + 2 : ℝ) * activeWeights c b m none - ‖closedPoint c b m‖ ^ 2 ∧
    ‖closedPoint c b m‖ ^ 2 < (b + 2 : ℝ) * activeWeights c b m none := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc, (show (1 : ℝ) + 1 = 2 by norm_num), projectedWeights]
    using margin_of_coordinate_bound (closedPoint_total hc hm) (activeWeights_pos hc hm none)
    (closedPoint_le_start_weight hc hm)

theorem enlarged_margin {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    projectedWeights c b m (some none) ≤
      (b + 2 : ℝ) * projectedWeights c b m (some none) - ‖projectedPoint c b m‖ ^ 2 ∧
    ‖projectedPoint c b m‖ ^ 2 < (b + 2 : ℝ) * projectedWeights c b m (some none) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc, (show (1 : ℝ) + 1 = 2 by norm_num), projectedWeights]
    using margin_of_coordinate_bound (projectedPoint_total hc hm)
    (sub_pos.mpr (projectionScale_lt_one hc hm)) (projectedPoint_le_start_weight hc hm)

theorem terminal_margin {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ‖closedPoint c b (2 ^ b)‖ ^ 2 < (b + 2 : ℝ) * terminalWeights c b none := by
  rw [closedPoint_terminal, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact mul_pos (by positivity) (terminalWeights_pos hc b none)

end
end SPLP.Star
