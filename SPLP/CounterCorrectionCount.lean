/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterSchedule

namespace SPLP.Counter
noncomputable section
open scoped Classical

/-- Count corrections by corral-size changes, without enumerating the
exponentially many cycles or testing individual dimensions. -/
theorem correction_sum_balance {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    (∑ t ∈ Finset.range m, if growthTime t then 0 else 1) +
      (corralSet c b m).ncard = m + 1 := by
  induction m with
  | zero => simp [corralSet_initial]
  | succ m ih =>
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ, corralSet_card_increment hc (by omega : m < 2 ^ b)]
    by_cases hg : growthTime m <;> simp only [hg, if_true, if_false] <;> omega

theorem correction_count_all_dimensions {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (∑ t ∈ Finset.range (2 ^ b), if growthTime t then 0 else 1) = 2 ^ b - (b + 1) := by
  have hh := correction_sum_balance hc (b := b) (m := 2 ^ b) le_rfl
  rw [corralSet_ncard_terminal hc] at hh
  omega

/-- The count applies to every actual legal run, including both deletion
conventions. minorCount counts affine projections, so subtracting one
counts its unique correction, if any. -/
theorem actual_correction_count {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (run : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) N) :
    (∑ m ∈ Finset.range N, (run.minorCount m - 1)) = 2 ^ b - (b + 1) := by
  have hN := wolfeRun_length hc run
  have hh : (∑ m ∈ Finset.range N, (run.minorCount m - 1)) =
      ∑ m ∈ Finset.range N, if growthTime m then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmN := Finset.mem_range.mp hm
    obtain ⟨hy, hC⟩ := wolfeRun_prefix hc run m hmN.le (by omega)
    have hs := run.step m hmN
    rw [hy, hC] at hs
    rcases counter_major_schedule hc (by omega : m < 2 ^ b) hs with ⟨hg, hn, _⟩ | ⟨hg, hn, _⟩
    · simp [hg, hn]
    · simp [hg, hn]
  rw [hh, hN]
  exact correction_count_all_dimensions hc b

/-- Every ratio actually eligible for a correction has positive warm
weight, strictly negative projected weight, and a positive denominator. -/
theorem eligible_correction_nonzero {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : CycleIndex b m) (hi : projectedWeights c b m i ≤ 0) :
    0 < warmWeights c b m i ∧ projectedWeights c b m i < 0 ∧
      0 < warmWeights c b m i - projectedWeights c b m i := by
  obtain ⟨j, rfl, hj⟩ := (projectedWeights_nonpos_iff hc hm i).mp hi
  have hw := activeWeights_pos hc hm (some j)
  have hz := projectedZero_neg hc hm j.property hj
  change 0 < activeWeights c b m (some j) ∧ projectedCorralCoefficient c b m j.val < 0 ∧
    0 < activeWeights c b m (some j) - projectedCorralCoefficient c b m j.val
  rw [projectedCorralCoefficient, if_neg hj]
  exact ⟨hw, hz, by linarith⟩

end
end SPLP.Counter
