/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterScalars

/-! The explicit counter scalars from equation `eq:cpscalars`.
All signs below follow from the actual finite reciprocal sums; no positivity
certificate or bound on a tail is taken as a hypothesis.
-/

namespace SPLP.Counter

noncomputable section

def reciprocalSum (c : ℝ) (B : Finset ℕ) : ℝ := ∑ j ∈ B, (width c j)⁻¹

def reciprocalSqSum (c : ℝ) (B : Finset ℕ) : ℝ := ∑ j ∈ B, ((width c j) ^ 2)⁻¹

def kappa (c : ℝ) (q : ℕ) (B : Finset ℕ) : ℝ :=
  (prefixWidth c q - prefixWidthSq c q * reciprocalSum c B) /
    (1 + prefixWidthSq c q * reciprocalSqSum c B)

def totalWeight (c : ℝ) (q : ℕ) (B : Finset ℕ) : ℝ :=
  reciprocalSum c B + kappa c q B * reciprocalSqSum c B

theorem reciprocalSum_nonneg {c : ℝ} (hc : 0 ≤ c) (B : Finset ℕ) :
    0 ≤ reciprocalSum c B := by
  exact Finset.sum_nonneg fun j _ => (inv_pos.mpr (width_pos hc j)).le

theorem reciprocalSqSum_nonneg (c : ℝ) (B : Finset ℕ) :
    0 ≤ reciprocalSqSum c B := by
  exact Finset.sum_nonneg fun j _ => inv_nonneg.mpr (sq_nonneg _)

theorem counter_denominator_pos (c : ℝ) (q : ℕ) (B : Finset ℕ) :
    0 < 1 + prefixWidthSq c q * reciprocalSqSum c B := by
  have hQ : 0 ≤ prefixWidthSq c q := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hE := reciprocalSqSum_nonneg c B
  positivity

theorem kappa_eq_prefix_sub (c : ℝ) (q : ℕ) (B : Finset ℕ) :
    kappa c q B = prefixWidth c q - prefixWidthSq c q * totalWeight c q B := by
  have hd := (counter_denominator_pos c q B).ne'
  unfold totalWeight kappa
  field_simp
  ring

theorem totalWeight_formula (c : ℝ) (q : ℕ) (B : Finset ℕ) :
    totalWeight c q B =
      (reciprocalSum c B + prefixWidth c q * reciprocalSqSum c B) /
        (1 + prefixWidthSq c q * reciprocalSqSum c B) := by
  have hd := (counter_denominator_pos c q B).ne'
  unfold totalWeight kappa
  field_simp
  ring

/-- Positivity and the upper bound for κ, uniformly including the initial empty bit set. -/
theorem kappa_bounds {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q)
    (B : Finset ℕ) (hB : ∀ j ∈ B, q < j) :
    0 < kappa c q B ∧ kappa c q B ≤ prefixWidth c q := by
  have hc0 : 0 ≤ c := by linarith
  have hD := prefixWidth_pos hc0 (show 0 < q by omega)
  have hQ := prefixWidthSq_pos hc0 (show 0 < q by omega)
  have hE1 := reciprocalSum_nonneg hc0 B
  have hE2 := reciprocalSqSum_nonneg c B
  have htail : reciprocalSum c B < (width c q)⁻¹ := by
    apply lt_trans ?_ (tail_bound_lt_inv_width hc hq)
    simpa [reciprocalSum] using
      reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) q (p := 1)
        (by decide) B hB
  have hratio := (prefix_square_bounds hc hq).2.1
  have hnum : 0 < prefixWidth c q - prefixWidthSq c q * reciprocalSum c B := by
    have h := (lt_div_iff₀ hQ).mp (htail.trans_le hratio)
    nlinarith
  refine ⟨div_pos hnum (counter_denominator_pos c q B), ?_⟩
  unfold kappa
  apply (div_le_iff₀ (counter_denominator_pos c q B)).mpr
  nlinarith [mul_nonneg hQ.le hE1, mul_nonneg hQ.le hE2]

/-- The prefix remainder in the sign proof is bounded by the preceding prefix. -/
theorem prefix_remainder_bounds {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ width c q * prefixWidth c q - prefixWidthSq c q ∧
    width c q * prefixWidth c q - prefixWidthSq c q < (width c q) ^ 2 := by
  have hd := width_pos (show 0 ≤ c by linarith) q
  have hprev : prefixWidth c (q - 1) < width c q := by
    simpa [Nat.sub_add_cancel hq] using prefixWidth_lt_next hc (q - 1)
  have hD : prefixWidth c q = prefixWidth c (q - 1) + width c q := by
    simpa only [prefixWidth, Nat.sub_add_cancel hq] using
      Finset.sum_range_succ (fun j => width c (j + 1)) (q - 1)
  have hQ : prefixWidthSq c q = prefixWidthSq c (q - 1) + (width c q) ^ 2 := by
    simpa only [prefixWidthSq, Nat.sub_add_cancel hq] using
      Finset.sum_range_succ (fun j => (width c (j + 1)) ^ 2) (q - 1)
  have hQprev : 0 ≤ prefixWidthSq c (q - 1) :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨sub_nonneg.mpr (prefix_square_bounds hc hq).1, ?_⟩
  nlinarith

/-- The master estimate applied to any finite tail: the weighted tail budget is < 1. -/
theorem weighted_tail_lt_one {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q)
    (B : Finset ℕ) (hB : ∀ j ∈ B, q < j) :
    width c q * reciprocalSum c B + (width c q) ^ 2 * reciprocalSqSum c B < 1 := by
  have hc0 : 0 < c := by linarith
  have hd := width_pos hc0.le q
  have hE1 : reciprocalSum c B < (c ^ q)⁻¹ / (c - 1) := by
    simpa [reciprocalSum] using
      reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) q (p := 1)
        (by decide) B hB
  have hE2 : reciprocalSqSum c B < ((c ^ q) ^ 2)⁻¹ / (c ^ 2 - 1) := by
    simpa [reciprocalSqSum, ← pow_mul, Nat.mul_comm 2 q] using
      reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) q (p := 2)
        (by decide) B hB
  obtain ⟨hρ0, hρ1⟩ := normalized_width_bounds hc hq
  obtain ⟨hmaster, hpos⟩ := master_estimate hc (by linarith) hρ1
  have hbudget :
      width c q * ((c ^ q)⁻¹ / (c - 1)) +
        (width c q) ^ 2 * (((c ^ q) ^ 2)⁻¹ / (c ^ 2 - 1)) < 1 := by
    have hrewrite : (width c q * (c ^ q)⁻¹) / (c - 1) +
        (width c q * (c ^ q)⁻¹) ^ 2 / (c ^ 2 - 1) =
        width c q * ((c ^ q)⁻¹ / (c - 1)) +
        (width c q) ^ 2 * (((c ^ q) ^ 2)⁻¹ / (c ^ 2 - 1)) := by
      simp only [mul_pow, inv_pow]
      ring
    rw [← hrewrite]
    linarith
  have h1 := mul_lt_mul_of_pos_left hE1 hd
  have h2 := mul_lt_mul_of_pos_left hE2 (sq_pos_of_pos hd)
  linarith

/-- The strict bound that makes every prefix coordinate positive. -/
theorem totalWeight_bounds {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q)
    (B : Finset ℕ) (hB : ∀ j ∈ B, q < j) :
    0 ≤ totalWeight c q B ∧ totalWeight c q B < (width c q)⁻¹ := by
  have hc0 : 0 ≤ c := by linarith
  have hd := width_pos hc0 q
  have hκ := kappa_bounds hc hq B hB
  have hE1 := reciprocalSum_nonneg hc0 B
  have hE2 := reciprocalSqSum_nonneg c B
  refine ⟨add_nonneg hE1 (mul_nonneg hκ.1.le hE2), ?_⟩
  rw [totalWeight_formula, inv_eq_one_div,
    div_lt_div_iff₀ (counter_denominator_pos c q B) hd]
  have hrem := prefix_remainder_bounds hc hq
  have hmul := mul_le_mul_of_nonneg_right hrem.2.le hE2
  have hbudget := weighted_tail_lt_one hc hq B hB
  nlinarith

/-- The empty-vertex coefficient is strictly positive (in fact greater than 3/4). -/
theorem start_weight_pos {c : ℝ} (hc : 3 ≤ c) {q : ℕ} (hq : 1 ≤ q)
    (B : Finset ℕ) (hB : ∀ j ∈ B, q < j) :
    3 / 4 < 1 - totalWeight c q B := by
  have hW : 4 ≤ width c q := by
    have h := width_mono (show 1 ≤ c by linarith) hq
    simp only [width, pow_one] at h
    unfold width
    linarith
  have hi : (width c q)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hW
  have hL := (totalWeight_bounds hc hq B hB).2
  norm_num at hi
  linarith

end
end SPLP.Counter
