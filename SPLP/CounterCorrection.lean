/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatio

namespace SPLP.Counter
noncomputable section

def warmWeights (c : ℝ) (b m : ℕ) :
    Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m}) → ℝ :=
  fun i => i.elim 0 (activeWeights c b m)

def correctedWeights (c : ℝ) (b m : ℕ) (θ : ℝ) :
    Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m}) → ℝ :=
  fun i => (1 - θ) * warmWeights c b m i + θ * projectedWeights c b m i

theorem warmWeights_nonneg {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∀ i, 0 ≤ warmWeights c b m i := by
  rintro (_ | i)
  · exact le_rfl
  · exact (activeWeights_pos hc hm i).le

theorem warmWeights_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, warmWeights c b m i) = 1 := by
  simpa [warmWeights, Fintype.sum_option] using activeWeights_sum c hm

theorem correctedWeights_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) (θ : ℝ) :
    (∑ i, correctedWeights c b m θ i) = 1 := by
  simp only [correctedWeights, Finset.sum_add_distrib, ← Finset.mul_sum,
    warmWeights_sum c hm, projectedWeights_sum c hm]
  ring


theorem warmWeights_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, warmWeights c b m i • enlargedVertices c b m i) = closedPoint c b m := by
  rw [Fintype.sum_option]
  change 0 • vertex (widths c b) (entering b m) +
    (∑ i, activeWeights c b m i • activeCorralVertices c b m i) = _
  simpa only [zero_smul, zero_add] using activeWeights_combination hc hm

theorem correctedWeights_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (t : ℝ) :
    (∑ i, correctedWeights c b m t i • enlargedVertices c b m i) =
      (1 - t) • closedPoint c b m + t • projectedPoint c b m := by
  simp only [correctedWeights, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    warmWeights_combination hc hm, projectedWeights_combination hc hm]

theorem projectedWeights_nonpos_iff {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m})) :
    projectedWeights c b m i ≤ 0 ↔
      ∃ j, i = some (some j) ∧ j.val ∉ ones b m := by
  rcases i with _ | (_ | j)
  · simp [projectedWeights, not_le_of_gt (insertionWeight_pos hc hm)]
  · simp [projectedWeights, not_le_of_gt (sub_pos.mpr (projectionScale_lt_one hc hm))]
  · simp only [Option.some.injEq, exists_eq_left']
    change projectedCorralCoefficient c b m j.val ≤ 0 ↔ j.val ∉ ones b m
    by_cases hjB : j.val ∈ ones b m
    · rw [projectedCorralCoefficient, if_pos hjB]
      simp only [hjB, not_true_eq_false, iff_false]
      exact not_le_of_gt (projectedOne_pos hc hm j.val)
    · rw [projectedCorralCoefficient, if_neg hjB]
      simp only [hjB, not_false_eq_true, iff_true]
      exact (projectedZero_neg hc hm j.property hjB).le

theorem projection_positive_of_no_active_zero {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (hfull : ∀ j ∈ corralIndices b m, j ∈ ones b m) :
    ∀ i, 0 < projectedWeights c b m i := by
  intro i
  apply lt_of_not_ge
  rw [projectedWeights_nonpos_iff hc hm]
  rintro ⟨j, _, hj⟩
  exact hj (hfull j.val j.property)

/-- On the zero-bit coordinates the actual warm/projection ratio is the
explicit scalar ratio proved strictly decreasing in `CounterRatio`. -/
theorem actual_correctionRatio (c : ℝ) (b m : ℕ)
    (j : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hj : j.val ∉ ones b m) :
    warmWeights c b m (some (some j)) /
      (warmWeights c b m (some (some j)) - projectedWeights c b m (some (some j))) =
      correctionRatio c b m j.val := by
  simp [warmWeights, activeWeights, projectedWeights, corralCoefficient,
    projectedCorralCoefficient, hj, correctionRatio]

/-- The ratio minimum is unique at the largest active zero bit, and is in
`(0,1)`. No choice of a minimum or tie-breaking hypothesis is supplied. -/
theorem correctionRatio_unique_minimum {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) :
    0 < correctionRatio c b m ν.val ∧ correctionRatio c b m ν.val < 1 ∧
    (∀ i, projectedWeights c b m i ≤ 0 → i ≠ some (some ν) →
      correctionRatio c b m ν.val < warmWeights c b m i /
        (warmWeights c b m i - projectedWeights c b m i)) := by
  refine ⟨(correctionRatio_bounds hc hm ν.property hνB).1,
    (correctionRatio_bounds hc hm ν.property hνB).2, ?_⟩
  intro i hi hne
  obtain ⟨j, rfl, hjB⟩ := (projectedWeights_nonpos_iff hc hm i).mp hi
  rw [actual_correctionRatio c b m j hjB]
  apply correctionRatio_strictAnti hc hm j.property ν.property hjB hνB
  apply lt_of_le_of_ne (hmax j.val j.property hjB)
  intro heq
  apply hne
  exact congrArg (fun x => some (some x)) (Subtype.ext heq)

theorem correctedWeights_zero_at_ratio {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m) :
    correctedWeights c b m (correctionRatio c b m ν.val) (some (some ν)) = 0 := by
  simp only [correctedWeights, warmWeights, Option.elim_some, activeWeights,
    corralCoefficient, if_neg hνB, projectedWeights, projectedCorralCoefficient]
  unfold correctionRatio
  have hw := (zeroCoefficient_bounds hc hm ν.property).1
  have hz := projectedZero_neg hc hm ν.property hνB
  have hd : zeroCoefficient c b m ν.val - projectedZero c b m ν.val ≠ 0 := by linarith
  field_simp
  ring

/-- At Wolfe's ratio parameter precisely the largest active zero bit vanishes;
every other maintained coefficient is strictly positive. -/
theorem correction_unique_zero {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) :
    correctedWeights c b m (correctionRatio c b m ν.val) (some (some ν)) = 0 ∧
    (∀ i, i ≠ some (some ν) → 0 < correctedWeights c b m (correctionRatio c b m ν.val) i) := by
  have hmin := correctionRatio_unique_minimum hc hm ν hνB hmax
  refine ⟨correctedWeights_zero_at_ratio hc hm ν hνB, ?_⟩
  intro i hne
  by_cases hz : 0 < projectedWeights c b m i
  · have hw := warmWeights_nonneg hc hm i
    have ha : 0 ≤ (1 - correctionRatio c b m ν.val) * warmWeights c b m i :=
      mul_nonneg (by linarith [hmin.2.1]) hw
    have hb := mul_pos hmin.1 hz
    exact add_pos_of_nonneg_of_pos ha hb
  · have hi := le_of_not_gt hz
    obtain ⟨j, rfl, hjB⟩ := (projectedWeights_nonpos_iff hc hm i).mp hi
    have hwr := (zeroCoefficient_bounds hc hm j.property).1
    have hzr := projectedZero_neg hc hm j.property hjB
    have hd : 0 < warmWeights c b m (some (some j)) - projectedWeights c b m (some (some j)) := by
      simp only [warmWeights, Option.elim_some, activeWeights, corralCoefficient, if_neg hjB,
        projectedWeights, projectedCorralCoefficient]
      linarith
    have hlt := (lt_div_iff₀ hd).mp (hmin.2.2 _ hi hne)
    unfold correctedWeights
    nlinarith

theorem correction_feasible_until_ratio {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val)
    {t : ℝ} (ht : 0 ≤ t) (htθ : t ≤ correctionRatio c b m ν.val) :
    ∀ i, 0 ≤ correctedWeights c b m t i := by
  have hθ := (correctionRatio_bounds hc hm ν.property hνB).1
  have hzero := correction_unique_zero hc hm ν hνB hmax
  intro i
  have hfeas : 0 ≤ correctedWeights c b m (correctionRatio c b m ν.val) i := by
    by_cases hi : i = some (some ν)
    · rw [hi, hzero.1]
    · exact (hzero.2 i hi).le
  have hw := warmWeights_nonneg hc hm i
  have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr htθ) hw) (mul_nonneg ht hfeas)
  have hid : (correctionRatio c b m ν.val - t) * warmWeights c b m i +
      t * correctedWeights c b m (correctionRatio c b m ν.val) i =
      correctionRatio c b m ν.val * correctedWeights c b m t i := by
    unfold correctedWeights
    ring
  rw [hid] at hh
  exact nonneg_of_mul_nonneg_right hh hθ

theorem correction_infeasible_beyond_ratio {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    {t : ℝ} (ht : correctionRatio c b m ν.val < t) :
    correctedWeights c b m t (some (some ν)) < 0 := by
  have hw := (zeroCoefficient_bounds hc hm ν.property).1
  have hz := projectedZero_neg hc hm ν.property hνB
  have hd : 0 < zeroCoefficient c b m ν.val - projectedZero c b m ν.val := by linarith
  have hlt := (div_lt_iff₀ hd).mp ht
  simp only [correctedWeights, warmWeights, Option.elim_some, activeWeights, corralCoefficient,
    if_neg hνB, projectedWeights, projectedCorralCoefficient]
  nlinarith

/-- The full feasible interval on Wolfe's correction segment is exactly
`[0,theta]`, and exactly one maintained vertex vanishes at its endpoint. -/
theorem correction_step_exact {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (ν : {j : Fin (b + 1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val) :
    (0 < correctionRatio c b m ν.val ∧ correctionRatio c b m ν.val < 1) ∧
    (∀ t : ℝ, 0 ≤ t → ((∀ i, 0 ≤ correctedWeights c b m t i) ↔ t ≤ correctionRatio c b m ν.val)) ∧
    (∀ i, correctedWeights c b m (correctionRatio c b m ν.val) i = 0 ↔ i = some (some ν)) ∧
    (∑ i, correctedWeights c b m (correctionRatio c b m ν.val) i = 1) := by
  refine ⟨correctionRatio_bounds hc hm ν.property hνB, ?_, ?_, correctedWeights_sum c hm _⟩
  · intro t ht
    constructor
    · intro hf
      by_contra hn
      exact (not_lt_of_ge (hf (some (some ν))))
        (correction_infeasible_beyond_ratio hc hm ν hνB (lt_of_not_ge hn))
    · exact correction_feasible_until_ratio hc hm ν hνB hmax ht
  · intro i
    have h := correction_unique_zero hc hm ν hνB hmax
    constructor
    · intro hz
      by_contra hn
      have := h.2 i hn
      linarith
    · rintro rfl
      exact h.1

end
end SPLP.Counter
