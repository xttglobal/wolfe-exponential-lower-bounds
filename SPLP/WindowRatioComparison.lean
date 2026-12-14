/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowInsertionScale

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ} {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ}

namespace SeparatedWidths
variable (h : SeparatedWidths d e a ρ)
include h

theorem coefficient_indicator_gap (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hmax : ∀ j ∈ W, j ≤ ν) (j : Fin n) (hj : j < ν) :
    (4 / 13 : ℝ) * coefficients d e F j ≤
      coefficients d e F j - coefficients d e F ν * F.solve (indicator W) j := by
  have hb := indicator_solve_bound F W ν hmax j
  rw [if_pos hj.le] at hb
  have hl := (h.coefficient_fixed_bounds F j).1
  have hu := (le_abs_self (coefficients d e F ν)).trans (h.coefficient_fixed_bounds F ν).2
  have hn : 0 ≤ coefficients d e F ν := (h.coefficients_pos F ν).le
  have hm := mul_le_mul hu hb (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) h.a_pos.le) (pow_nonneg h.rho_pos.le _))
  have hjν : j.val + (ν.val - j.val) = ν.val := Nat.add_sub_of_le hj.le
  have hid : ρ ^ ν.val * (2 : ℝ) ^ (ν.val - j.val) =
      ρ ^ j.val * (2 * ρ) ^ (ν.val - j.val) := by
    calc
      _ = (ρ ^ j.val * ρ ^ (ν.val - j.val)) * (2 : ℝ) ^ (ν.val - j.val) := by
        rw [← pow_add, hjν]
      _ = _ := by rw [mul_pow]; ring
  have hp : (2 * ρ) ^ (ν.val - j.val) ≤ (1 / 5 : ℝ) := by
    have hdiff : ν.val - j.val ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdiff
    rw [hm, pow_succ]
    have hx : (2 * ρ) ^ m ≤ 1 := pow_le_one₀ (by linarith [h.rho_pos]) (by linarith [h.rho_le])
    nlinarith [h.rho_pos, h.rho_le]
  have he : ((3 / 2 : ℝ) * a * ρ ^ ν.val) * (2 : ℝ) ^ (ν.val - j.val) ≤
      (3 / 10 : ℝ) * a * ρ ^ j.val := by
    calc
      _ = ((3 / 2 : ℝ) * a) * (ρ ^ j.val * (2 * ρ) ^ (ν.val - j.val)) := by
        rw [← hid]
        ring
      _ ≤ ((3 / 2 : ℝ) * a) * (ρ ^ j.val * (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (pow_nonneg h.rho_pos.le _))
          (mul_nonneg (by norm_num) h.a_pos.le)
      _ = _ := by ring
  have hz := mul_le_mul_of_nonneg_left (le_abs_self (F.solve (indicator W) j)) hn
  have ht := hz.trans (hm.trans he)
  nlinarith only [ht, hl]

theorem old_projection_at_max_neg (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hν : ν ∈ W)
    (hmax : ∀ j ∈ W, j ≤ ν) : oldProjectionWeights d e F W ν < 0 := by
  have he := congrFun (old_projection_decomposition d e F W) ν
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, indicator_solve_at_max F W ν hν hmax, mul_one] at he
  have ht := h.enteringWeight_lower F W ν hQ hW hmax
  have ha := h.reciprocal_solve_upper F ν
  have hp : 0 < a * ρ ^ ν.val := mul_pos h.a_pos (pow_pos h.rho_pos _)
  nlinarith only [he, ht, ha, hp]

theorem old_projection_above_pos (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hmax : ∀ j ∈ W, j ≤ ν) (j : Fin n) (hj : ν < j) : 0 < oldProjectionWeights d e F W j := by
  have he := congrFun (old_projection_decomposition d e F W) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, indicator_solve_above F W ν hmax j hj,
    mul_zero, sub_zero] at he
  rw [he]
  exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 31 / 40) h.a_pos)
    (pow_pos h.rho_pos _)).trans_le (h.reciprocal_solve_lower F j)

/-- Positivity of the reciprocal solve removes the need for perturbation-error
estimates in the strict comparison. -/
theorem old_projection_cross_lt (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hν : ν ∈ W)
    (hmax : ∀ j ∈ W, j ≤ ν) (j : Fin n) (hj : j ≠ ν) :
    coefficients d e F j * oldProjectionWeights d e F W ν <
      coefficients d e F ν * oldProjectionWeights d e F W j := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · have ht := h.enteringWeight_positive F W hQ hW
    have htl := h.enteringWeight_lower_positive_index F W ν hQ hW hmax (by omega)
    have hp : 0 < a * ρ ^ ν.val := mul_pos h.a_pos (pow_pos h.rho_pos _)
    have hAν := h.reciprocal_solve_upper F ν
    have hstrong : F.solve (fun r => (e r)⁻¹) ν < (4 / 13 : ℝ) * enteringWeight d e F W := by
      nlinarith only [htl, hAν, hp]
    have hgap := mul_le_mul_of_nonneg_left (h.coefficient_indicator_gap F W ν hmax j hj) ht.le
    have hcj := h.coefficients_pos F j
    have hm := mul_lt_mul_of_pos_right hstrong hcj
    have hAj : 0 < F.solve (fun r => (e r)⁻¹) j :=
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 31 / 40) h.a_pos)
        (pow_pos h.rho_pos _)).trans_le (h.reciprocal_solve_lower F j)
    have hpos := mul_pos (h.coefficients_pos F ν) hAj
    have hej := congrFun (old_projection_decomposition d e F W) j
    have heν := congrFun (old_projection_decomposition d e F W) ν
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hej heν
    rw [indicator_solve_at_max F W ν hν hmax, mul_one] at heν
    rw [hej, heν]
    nlinarith only [hm, hgap, hpos]
  · have hn := h.old_projection_at_max_neg F W ν hQ hW hν hmax
    have hp := h.old_projection_above_pos F W ν hmax j hj
    exact (mul_neg_of_pos_of_neg (h.coefficients_pos F j) hn).trans
      (mul_pos (h.coefficients_pos F ν) hp)

theorem old_projection_unique_ratio (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hW : gammaSum F W ≤ 0) (hν : ν ∈ W)
    (hmax : ∀ j ∈ W, j ≤ ν) (j : Fin n) (hj : j ≠ ν)
    (hzj : oldProjectionWeights d e F W j ≤ 0) :
    coefficients d e F ν / (coefficients d e F ν - oldProjectionWeights d e F W ν) <
      coefficients d e F j / (coefficients d e F j - oldProjectionWeights d e F W j) := by
  have hneg := h.old_projection_at_max_neg F W ν hQ hW hν hmax
  have hνpos := h.coefficients_pos F ν
  have hjpos := h.coefficients_pos F j
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  have hc := h.old_projection_cross_lt F W ν hQ hW hν hmax j hj
  nlinarith only [hc]

end SeparatedWidths
end
end SPLP.Window
