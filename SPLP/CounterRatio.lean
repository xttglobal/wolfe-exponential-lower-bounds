/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterProjection

namespace SPLP.Counter
noncomputable section

/-- An exact rational bound replacing the manuscript's decimal comparison. -/
theorem width_adjacent_separation {c : ℝ} (hc : 3 ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    5 * width c r ≤ 2 * width c (r + 1) := by
  have hp : c ≤ c ^ r := by simpa using pow_le_pow_right₀ (show 1 ≤ c by linarith) hr
  unfold width
  rw [pow_succ]
  nlinarith

theorem width_two_step_separation {c : ℝ} (hc : 3 ≤ c) (r : ℕ) :
    2 * width c r < width c (r + 2) := by
  have hp : 1 ≤ c ^ r := one_le_pow₀ (show 1 ≤ c by linarith)
  have hcp : 9 ≤ c ^ 2 := by nlinarith
  unfold width
  rw [pow_add]
  nlinarith

/-- The strict reciprocal-width inequality used in the unique ratio test. -/
theorem reciprocal_step_strict {c K : ℝ} (hc : 3 ≤ c) {β : ℕ} (hβ : 2 ≤ β)
    (hK : K ≤ width c (β - 2)) :
    (width c β)⁻¹ + K * ((width c β)^2)⁻¹ <
      (width c (β - 1))⁻¹ - (width c β)⁻¹ := by
  have hprev := width_pos (show 0 ≤ c by linarith) (β - 1)
  have hcur := width_pos (show 0 ≤ c by linarith) β
  have hsep : 5 * width c (β - 1) ≤ 2 * width c β := by
    simpa [Nat.sub_add_cancel (show 1 ≤ β by omega)] using
      width_adjacent_separation hc (r := β - 1) (by omega)
  have htwo : 2 * width c (β - 2) < width c β := by
    simpa [Nat.sub_add_cancel hβ] using width_two_step_separation hc (β - 2)
  have hK2 : 2 * K < width c β := by linarith
  have hcross : 2 * width c (β - 1) * width c β + K * width c (β - 1) < (width c β)^2 := by
    have h1 := mul_lt_mul_of_pos_right hK2 hprev
    have h2 := mul_le_mul_of_nonneg_right hsep hcur.le
    nlinarith
  field_simp
  nlinarith

theorem sum_tail_step (B : Finset ℕ) (f : ℕ → ℝ) (r : ℕ) :
    (∑ β ∈ B.filter (r < ·), f β) =
      (if r + 1 ∈ B then f (r + 1) else 0) + ∑ β ∈ B.filter (r + 1 < ·), f β := by
  have hs : (∑ β ∈ B, if β = r + 1 then f β else 0) =
      (if r + 1 ∈ B then f (r + 1) else 0) := by simp
  rw [← hs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs <;> try omega
  all_goals ring

theorem coefficientTail_step (c : ℝ) (b m r : ℕ) :
    coefficientTail c b m r =
      (if r + 1 ∈ bitSet b m then (width c (r + 1))⁻¹ +
        kappa c (prefixLength b m) (bitSet b m) * ((width c (r + 1))^2)⁻¹ else 0) +
      coefficientTail c b m (r + 1) := by
  simp only [coefficientTail_formula]
  exact sum_tail_step _ _ _

def zeroWeightAt (c : ℝ) (b m r : ℕ) : ℝ := (width c r)⁻¹ - coefficientTail c b m r

theorem zeroWeightAt_succ_lt {c : ℝ} (hc : 3 ≤ c) {b m r : ℕ} (hm : m < 2 ^ b)
    (hr : prefixLength b m + 2 ≤ r) : zeroWeightAt c b m (r + 1) < zeroWeightAt c b m r := by
  have hq := (prefixLength_bounds hm).1
  have hk := (kappa_bounds hc hq (bitSet b m) (bitSet_after_prefix hm)).2
  have hD := prefixWidth_lt_next hc (prefixLength b m)
  have hmono := width_mono (show 1 ≤ c by linarith)
    (show prefixLength b m + 1 ≤ r + 1 - 2 by omega)
  have hK : kappa c (prefixLength b m) (bitSet b m) ≤ width c (r + 1 - 2) := by linarith
  have hstep := reciprocal_step_strict hc (β := r + 1) (by omega) hK
  have hd : width c r < width c (r + 1) := by
    have h := width_adjacent_separation hc (r := r) (by omega)
    have hp := width_pos (show 0 ≤ c by linarith) r
    linarith
  have hinv := inv_lt_inv₀ (width_pos (show 0 ≤ c by linarith) (r + 1))
    (width_pos (show 0 ≤ c by linarith) r)
  simp only [Nat.add_sub_cancel] at hstep
  unfold zeroWeightAt
  rw [coefficientTail_step c b m r]
  split_ifs
  · linarith
  · simpa only [zero_add] using sub_lt_sub_right (hinv.mpr hd) (coefficientTail c b m (r + 1))

theorem zeroWeightAt_strictAnti {c : ℝ} (hc : 3 ≤ c) {b m r s : ℕ} (hm : m < 2 ^ b)
    (hr : prefixLength b m + 2 ≤ r) (hrs : r < s) :
    zeroWeightAt c b m s < zeroWeightAt c b m r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hrs
  induction d with
  | zero => simpa using zeroWeightAt_succ_lt hc hm hr
  | succ d ih =>
    exact (zeroWeightAt_succ_lt hc hm (r := r + d + 1) (by omega)).trans (ih (by omega))

theorem active_zero_after_prefix {b m : ℕ} (hm : m < 2 ^ b) {r : Fin (b + 1)}
    (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) : prefixLength b m < r.val := by
  have hrq := (Finset.mem_filter.mp hr).2
  have hm0 : m ≠ 0 := by
    intro h
    simp [h, prefixLength] at hrq
    omega
  obtain ⟨j, hj, hjq⟩ := firstOne_mem hm0 hm
  have hne : r.val ≠ prefixLength b m := by
    intro h
    have : r = j := Fin.ext (by omega)
    exact hrB (this ▸ hj)
  omega

theorem zeroCoefficient_strictAnti {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r s : Fin (b + 1)} (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) (hrs : r < s) :
    zeroCoefficient c b m s < zeroCoefficient c b m r := by
  have hpre := active_zero_after_prefix hm hr hrB
  exact zeroWeightAt_strictAnti hc hm (r := r.val + 1) (s := s.val + 1) (by omega)
    (Nat.add_lt_add_right hrs 1)

theorem reciprocalSum_partition (c : ℝ) (B : Finset ℕ) (r : ℕ) :
    reciprocalSum c B = reciprocalSum c (B.filter (· ≤ r)) + reciprocalSum c (B.filter (r < ·)) := by
  simpa [reciprocalSum, not_le] using
    (Finset.sum_filter_add_sum_filter_not B (fun β => β ≤ r) (fun β => (width c β)⁻¹)).symm

/-- In fact every active zero-bit coefficient of the enlarged projection is
strictly negative. The manuscript only needs this at the largest zero bit. -/
theorem projectedZero_neg {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r : Fin (b + 1)} (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    projectedZero c b m r < 0 := by
  have hq := (prefixLength_bounds hm).1
  have hrq := (Finset.mem_filter.mp hr).2
  have hrnot : r.val + 1 ∉ bitSet b m := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    have : j = r := Fin.ext (by omega)
    exact hrB (this ▸ hj)
  let T := insert (r.val + 1) ((bitSet b m).filter (· ≤ r.val + 1))
  have hT : ∀ β ∈ T, prefixLength b m < β := by
    intro β hβ
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · omega
    · exact bitSet_after_prefix hm β (Finset.mem_filter.mp hβ).1
  have hsum : reciprocalSum c T = (widths c b r)⁻¹ +
      reciprocalSum c ((bitSet b m).filter (· ≤ r.val + 1)) := by
    unfold reciprocalSum T
    rw [Finset.sum_insert (by simp [hrnot])]
    rfl
  have htail : reciprocalSum c T < (width c (prefixLength b m))⁻¹ := by
    apply lt_trans ?_ (tail_bound_lt_inv_width hc hq)
    simpa [reciprocalSum] using reciprocal_width_power_sum_lt_of_gt
      (show 1 < c by linarith) (prefixLength b m) (p := 1) (by decide) T hT
  have hratio := (prefix_square_bounds hc hq).2.1
  have hpart := reciprocalSum_partition c (bitSet b m) (r.val + 1)
  rw [hsum] at htail
  unfold projectedZero insertionWeight projectionScale
  linarith

theorem correction_denominator (c : ℝ) (b m : ℕ) (r : Fin (b + 1)) :
    zeroCoefficient c b m r - projectedZero c b m r = insertionWeight c b m -
      kappa c (prefixLength b m) (bitSet b m) *
        reciprocalSqSum c ((bitSet b m).filter (fun β => r.val + 1 < β)) := by
  unfold zeroCoefficient coefficientTail projectedZero
  ring

theorem correction_denominator_mono {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r s : Fin (b + 1)} (hrs : r ≤ s) :
    zeroCoefficient c b m r - projectedZero c b m r ≤
      zeroCoefficient c b m s - projectedZero c b m s := by
  rw [correction_denominator, correction_denominator]
  have hk := (kappa_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)).1
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro β hβ
    obtain ⟨hβB, hsβ⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨hβB, by change r.val ≤ s.val at hrs; omega⟩
  · intro β _ _
    exact inv_nonneg.mpr (sq_nonneg _)

def correctionRatio (c : ℝ) (b m : ℕ) (r : Fin (b + 1)) : ℝ :=
  zeroCoefficient c b m r / (zeroCoefficient c b m r - projectedZero c b m r)

theorem correctionRatio_bounds {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r : Fin (b + 1)} (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    0 < correctionRatio c b m r ∧ correctionRatio c b m r < 1 := by
  have hw := (zeroCoefficient_bounds hc hm hr).1
  have hz := projectedZero_neg hc hm hr hrB
  have hd : 0 < zeroCoefficient c b m r - projectedZero c b m r := by linarith
  exact ⟨div_pos hw hd, (div_lt_one hd).mpr (by linarith)⟩

theorem correctionRatio_strictAnti {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {r s : Fin (b + 1)} (hr : r ∈ corralIndices b m) (hs : s ∈ corralIndices b m)
    (hrB : r ∉ ones b m) (hsB : s ∉ ones b m) (hrs : r < s) :
    correctionRatio c b m s < correctionRatio c b m r := by
  have hw := (zeroCoefficient_bounds hc hm hs).1
  have hzr := projectedZero_neg hc hm hr hrB
  have hzs := projectedZero_neg hc hm hs hsB
  have hwr := (zeroCoefficient_bounds hc hm hr).1
  have hdr : 0 < zeroCoefficient c b m r - projectedZero c b m r := by linarith
  have hds : 0 < zeroCoefficient c b m s - projectedZero c b m s := by linarith
  have hdmono := correction_denominator_mono hc hm hrs.le
  have hnum := zeroCoefficient_strictAnti hc hm hr hrB hrs
  unfold correctionRatio
  calc
    _ ≤ zeroCoefficient c b m s / (zeroCoefficient c b m r - projectedZero c b m r) :=
      div_le_div_of_nonneg_left hw.le hdr hdmono
    _ < _ := (div_lt_div_iff_of_pos_right hdr).mpr hnum

end
end SPLP.Counter
