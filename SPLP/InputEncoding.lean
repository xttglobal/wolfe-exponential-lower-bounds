/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RunScalars
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace SPLP.Encoding
noncomputable section

def unsignedBits (a : ℕ) : ℕ := a.log2 + 1

theorem nat_log2_le_logb (a : ℕ) : (a.log2 : ℝ) ≤ Real.logb 2 a := by
  by_cases ha : a = 0
  · simp [ha]
  have hp : (2 : ℝ) ^ a.log2 ≤ a := by exact_mod_cast Nat.log2_self_le ha
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using h

/-- The strict numerical bit claim printed for both graph input families. -/
theorem unsignedBits_lt {c a r : ℕ} (hc : 2 ≤ c) (ha : a < 2 * c ^ r) :
    (unsignedBits a : ℝ) < r * Real.logb 2 c + 2 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hlog : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ c by omega))
  by_cases ha0 : a = 0
  · simp only [ha0, unsignedBits, Nat.log2_zero, zero_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hlog]
  have haR : (0 : ℝ) < a := by exact_mod_cast (Nat.pos_of_ne_zero ha0)
  have hlt : (a : ℝ) < 2 * (c : ℝ) ^ r := by exact_mod_cast ha
  have h := Real.logb_lt_logb (b := 2) (by norm_num) haR hlt
  rw [Real.logb_mul (by norm_num) (pow_ne_zero _ hc0.ne'), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hn := nat_log2_le_logb a
  simp only [unsignedBits, Nat.cast_add, Nat.cast_one]
  linarith

/-- Total length of the explicit list c,c²,...,cʳ. -/
theorem powers_total_bits (c r : ℕ) :
    (∑ j : Fin r, unsignedBits (c ^ (j.val + 1))) ≤ (c.log2 + 1) * r ^ 2 + r := by
  calc
    _ ≤ ∑ _j : Fin r, ((c.log2 + 1) * r + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have h := log2_le_of_le_pow (le_refl (c ^ (j.val + 1)))
      have hm := Nat.mul_le_mul_left (c.log2 + 1) (show j.val + 1 ≤ r by omega)
      unfold unsignedBits
      omega
    _ = _ := by simp; ring

/-- Turn the concrete integer-log bound into an explicit multiple of
d² log₂(c), without leaving the claimed asymptotic interpretation implicit. -/
theorem rationalBits_real_bound {c d A : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) (q : ℚ)
    (hq : rationalBits q ≤ A * (c.log2 + 1) * d ^ 2 + 3) :
    (rationalBits q : ℝ) ≤ (2 * A + 3 : ℕ) * (d : ℝ) ^ 2 * Real.logb 2 c := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hlog : 1 ≤ Real.logb 2 c := by
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hcR
    simpa using hh
  have hl : (c.log2 : ℝ) + 1 ≤ 2 * Real.logb 2 c := by linarith [nat_log2_le_logb c]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hprod : 1 ≤ (d : ℝ) ^ 2 * Real.logb 2 c := by nlinarith
  have hqR : (rationalBits q : ℝ) ≤ A * ((c.log2 : ℝ) + 1) * (d : ℝ) ^ 2 + 3 := by exact_mod_cast hq
  have hm := mul_le_mul_of_nonneg_right hl (mul_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A) (sq_nonneg (d : ℝ)))
  push_cast
  nlinarith

theorem powers_total_bits_real {c r : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ((∑ j : Fin r, unsignedBits (c ^ (j.val + 1))) : ℝ) ≤
      3 * (r : ℝ) ^ 2 * Real.logb 2 c := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hlog : 1 ≤ Real.logb 2 c := by
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hcR
    simpa using hh
  have hl : (c.log2 : ℝ) + 1 ≤ 2 * Real.logb 2 c := by linarith [nat_log2_le_logb c]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hprod : (r : ℝ) ≤ (r : ℝ) ^ 2 * Real.logb 2 c :=
    hr2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (sq_nonneg (r : ℝ)))
  have hbits : ((∑ j : Fin r, unsignedBits (c ^ (j.val + 1))) : ℝ) ≤
      ((c.log2 : ℝ) + 1) * (r : ℝ) ^ 2 + r := by exact_mod_cast powers_total_bits c r
  have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg (r : ℝ))
  nlinarith

end
end SPLP.Encoding

namespace SPLP
noncomputable section

theorem RunBinaryEncoded.real_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N c d A : ℕ}
    {run : WolfeRun oracle start N} (hc : 2 ≤ c) (hd : 1 ≤ d)
    (h : RunBinaryEncoded run (A * (c.log2 + 1) * d ^ 2 + 3)) :
    ∀ x, RunScalar run x → ∃ q : ℚ, (q : ℝ) = x ∧
      (Encoding.rationalBits q : ℝ) ≤ (2 * A + 3 : ℕ) * (d : ℝ) ^ 2 * Real.logb 2 c := by
  intro x hx
  obtain ⟨q, hq, hb⟩ := h x hx
  exact ⟨q, hq, Encoding.rationalBits_real_bound hc hd q hb⟩

end
end SPLP
