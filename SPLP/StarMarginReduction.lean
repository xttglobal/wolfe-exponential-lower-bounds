/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarUniformMargin

/-! Reduce the positive-state minimum to the first corral and a uniform
lower bound for every later state. No enumeration of counter states. -/
namespace SPLP.Star
noncomputable section
open Counter

theorem closedPoint_total_formula {c : ℝ} {b m : ℕ} (hm : m < 2 ^ b) :
    total (closedPoint c b m) = (prefixLength b m : ℝ) -
      prefixWidth c (prefixLength b m) * totalWeight c (prefixLength b m) (bitSet b m) -
      kappa c (prefixLength b m) (bitSet b m) * reciprocalSum c (bitSet b m) := by
  have hcoord : ∀ i : Fin (b + 1), closedPoint c b m i =
      (if i.val < prefixLength b m then
        1 - widths c b i * totalWeight c (prefixLength b m) (bitSet b m) else 0) -
      (if i ∈ Counter.ones b m then
        kappa c (prefixLength b m) (bitSet b m) * (widths c b i)⁻¹ else 0) := by
    intro i
    by_cases hp : i.val < prefixLength b m
    · have hn : i ∉ Counter.ones b m := by
        intro hi
        have := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        omega
      simp [closedPoint_apply hm, hp, hn]
    · by_cases hi : i ∈ Counter.ones b m <;>
        simp [closedPoint_apply hm, hp, hi, div_eq_mul_inv]
  unfold total
  simp_rw [hcoord]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun i => i ∈ Counter.ones b m) = Counter.ones b m := by
    ext i; simp
  rw [hfilter]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (b + 1) => i.val < prefixLength b m),
      (1 - width c (i.val + 1) * totalWeight c (prefixLength b m) (bitSet b m))) -
      (∑ i ∈ Counter.ones b m, kappa c (prefixLength b m) (bitSet b m) *
        (width c (i.val + 1))⁻¹) = _
  rw [sum_fin_prefix (prefixLength_bounds hm).2
      (fun j => 1 - width c (j + 1) * totalWeight c (prefixLength b m) (bitSet b m)),
    sum_one_bits b m (fun j => kappa c (prefixLength b m) (bitSet b m) * (width c j)⁻¹),
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [prefixWidth, reciprocalSum]

theorem margin_formula {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    margin c b m = (b + 2 : ℝ) - prefixLength b m +
      (prefixWidth c (prefixLength b m) - b - 2) *
        totalWeight c (prefixLength b m) (bitSet b m) +
      kappa c (prefixLength b m) (bitSet b m) * reciprocalSum c (bitSet b m) := by
  rw [margin, coefficient_nonterminal c hm, ← closedPoint_total hc hm,
    closedPoint_total_formula hm]
  ring

theorem prefixWidth_ge_four {c : ℝ} (hc : 3 ≤ c) (q : ℕ) :
    4 * (q : ℝ) ≤ prefixWidth c q := by
  calc
    _ = ∑ _ ∈ Finset.range q, (4 : ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have h := width_mono (show 1 ≤ c by linarith) (show 1 ≤ j + 1 by omega)
      simp only [width, pow_one] at h
      change 4 ≤ 1 + c ^ (j + 1)
      linarith

theorem prefix_le_of_two {b m : ℕ} (hm2 : 2 ≤ m) (hm : m < 2 ^ b) :
    prefixLength b m + 1 ≤ b := by
  have hlog : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hm2)
  have hloglt := (Nat.log2_lt (by omega : m ≠ 0)).mpr hm
  simp only [prefixLength, if_neg (by omega : m ≠ 0)]
  omega

/-- All completed states except initialization and the first insertion have
margin at least three, in every dimension at least three. -/
theorem margin_after_first {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hb : 2 ≤ b) (hm2 : 2 ≤ m) (hm : m ≤ 2 ^ b) : 3 ≤ margin c b m := by
  by_cases ht : m = 2 ^ b
  · subst m
    rw [margin_terminal hc]
    have hr : 3 / 4 ≤ c / (1 + c) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + c)]; linarith
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hp := mul_nonneg (show 0 ≤ (b : ℝ) - 2 by linarith)
      (show 0 ≤ c / (1 + c) by linarith)
    nlinarith
  have hlt : m < 2 ^ b := by omega
  have hq := prefix_le_of_two hm2 hlt
  by_cases hnear : prefixLength b m + 1 = b
  · have hq1 := (prefixLength_bounds hlt).1
    have hqR : (prefixLength b m : ℝ) + 1 = b := by exact_mod_cast hnear
    have hq1R : (1 : ℝ) ≤ prefixLength b m := by exact_mod_cast hq1
    have hD := prefixWidth_ge_four hc (prefixLength b m)
    have hL := (totalWeight_bounds hc hq1 (bitSet b m) (bitSet_after_prefix hlt)).1
    have hK := (kappa_bounds hc hq1 (bitSet b m) (bitSet_after_prefix hlt)).1
    have hE := reciprocalSum_nonneg (show 0 ≤ c by linarith) (bitSet b m)
    have hp := mul_nonneg (show 0 ≤ prefixWidth c (prefixLength b m) - b - 2 by linarith) hL
    have hKE := mul_nonneg hK.le hE
    rw [margin_formula hc hlt]
    linarith
  · have hqR : (prefixLength b m : ℝ) + 2 ≤ b := by exact_mod_cast (show prefixLength b m + 2 ≤ b by omega)
    have ha := coefficient_gt hc hlt
    have hn := norm_sq_le_prefix hc hlt
    have hp := mul_nonneg (show 0 ≤ (b : ℝ) - prefixLength b m - 2 by linarith)
      (show 0 ≤ startCoefficient c b m by linarith)
    unfold margin
    nlinarith

theorem bitSet_first {b : ℕ} (hb : 0 < b) : bitSet b 1 = {b + 1} := by
  have ho : Counter.ones b 1 = {⟨b, by omega⟩} := by
    ext i
    simp only [Counter.ones, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Finset.mem_singleton, Fin.ext_iff]
    have := i.isLt
    omega
  simp [bitSet, ho]

/-- The first-corral expression in the manuscript's dimension `r`. -/
def firstMargin (c : ℝ) (r : ℕ) : ℝ :=
  1 + prefixWidth c r * (prefixWidth c r - r - 1) / prefixWidthSq c r

theorem margin_first {c : ℝ} (hc : 3 ≤ c) {b : ℕ} (hb : 0 < b) :
    margin c b 1 = firstMargin c (b + 1) := by
  have hm : 1 < 2 ^ b := Nat.one_lt_pow (by omega) (by decide)
  have hq : prefixLength b 1 = b := by
    have hl : Nat.log2 1 = 0 := by decide
    simp [prefixLength, hl]
  have hD : prefixWidth c (b + 1) = prefixWidth c b + width c (b + 1) := by
    simp [prefixWidth, Finset.sum_range_succ]
  have hQ : prefixWidthSq c (b + 1) = prefixWidthSq c b + (width c (b + 1)) ^ 2 := by
    simp [prefixWidthSq, Finset.sum_range_succ]
  have hd : width c (b + 1) ≠ 0 := (width_pos (show 0 ≤ c by linarith) _).ne'
  have hden : prefixWidthSq c b + (width c (b + 1)) ^ 2 ≠ 0 := by
    rw [← hQ]
    exact (prefixWidthSq_pos (show 0 ≤ c by linarith) (by omega : 0 < b + 1)).ne'
  have hL : totalWeight c b {b + 1} =
      (prefixWidth c b + width c (b + 1)) /
        (prefixWidthSq c b + (width c (b + 1)) ^ 2) := by
    rw [totalWeight_formula]
    apply (div_eq_iff (counter_denominator_pos c b {b + 1}).ne').2
    simp only [reciprocalSum, reciprocalSqSum, Finset.sum_singleton]
    field_simp [hd, hden]
    ring
  rw [margin_formula hc hm, hq, bitSet_first hb, kappa_eq_prefix_sub, hL]
  simp only [reciprocalSum, Finset.sum_singleton, firstMargin, hD, hQ, Nat.cast_add, Nat.cast_one]
  field_simp [hd, hden]
  ring

end
end SPLP.Star
