/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LeastSquaresEncoding

namespace SPLP.Encoding
noncomputable section

theorem FractionBound.abs_le {x : ℝ} {H : ℕ} (hx : FractionBound x H) : |x| ≤ H := by
  obtain ⟨a, d, hd, ha, _, rfl⟩ := hx
  have haR : (a.natAbs : ℝ) ≤ H := by exact_mod_cast ha
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.cast_natAbs, Int.cast_abs] at haR
  rw [abs_div, show |(d : ℝ)| = (d : ℝ) from abs_of_nonneg (Nat.cast_nonneg d)]
  exact (div_le_self (abs_nonneg _) hdR).trans haR

/-- The gradient may have a large numerator, but its common-denominator
bound alone gives the separation from zero needed in the manuscript. -/
def DenominatorBound (x : ℝ) (H : ℕ) : Prop :=
  ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ x = (a : ℝ) / d

theorem DenominatorBound.nonzero_lower {x : ℝ} {H : ℕ}
    (hx : DenominatorBound x H) (hx0 : x ≠ 0) : 1 / (H : ℝ) ≤ |x| := by
  obtain ⟨a, d, hd, hdH, rfl⟩ := hx
  have ha : a ≠ 0 := by intro h; subst a; simp at hx0
  have haN : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have haR : (1 : ℝ) ≤ |(a : ℝ)| := by
    have hh : (1 : ℝ) ≤ a.natAbs := by exact_mod_cast haN
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdHR : (d : ℝ) ≤ H := by exact_mod_cast hdH
  rw [abs_div, abs_of_pos hdR]
  exact (one_div_le_one_div_of_le hdR hdHR).trans (div_le_div_of_nonneg_right haR hdR.le)

theorem CommonFractionBound.gradient_denominator {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b v : ι → ℤ) {u : κ → ℝ} {B D : ℕ}
    (hu : CommonFractionBound u B) (hD : 0 < D) :
    DenominatorBound
      (inner ℝ ((D : ℝ)⁻¹ • intVector v)
        ((∑ j, u j • ((D : ℝ)⁻¹ • intColumns A j)) - (D : ℝ)⁻¹ • intVector b))
      (D ^ 2 * B) := by
  obtain ⟨a, d, hd, hdB, ha⟩ := hu
  let r : ι → ℤ := fun i => (∑ j, A i j * a j) - b i * d
  let num : ℤ := ∑ i, v i * r i
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hres (i : ι) :
      (((∑ j, u j • ((D : ℝ)⁻¹ • intColumns A j)) - (D : ℝ)⁻¹ • intVector b) i) =
        (r i : ℝ) / ((D : ℝ) * d) := by
    simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      intColumns, intVector, r, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [sub_div, Finset.sum_div]
    have he (j : κ) : u j * ((D : ℝ)⁻¹ * (A i j : ℝ)) = (A i j : ℝ) * a j / ((D : ℝ) * d) := by
      rw [(ha j).2]
      field_simp
    simp only [he]
    field_simp
  refine ⟨num, D ^ 2 * d, by positivity, Nat.mul_le_mul_left (D ^ 2) hdB, ?_⟩
  change (∑ i, ((∑ j, u j • ((D : ℝ)⁻¹ • intColumns A j)) - (D : ℝ)⁻¹ • intVector b) i *
    ((D : ℝ)⁻¹ * (v i : ℝ))) = _
  simp only [hres, num, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem CommonFractionBound.gradient_nonzero_lower {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b v : ι → ℤ) {u : κ → ℝ} {B D : ℕ}
    (hu : CommonFractionBound u B) (hD : 0 < D)
    (hne : inner ℝ ((D : ℝ)⁻¹ • intVector v)
      ((∑ j, u j • ((D : ℝ)⁻¹ • intColumns A j)) - (D : ℝ)⁻¹ • intVector b) ≠ 0) :
    1 / ((D : ℝ) ^ 2 * B) ≤
      |inner ℝ ((D : ℝ)⁻¹ • intVector v)
        ((∑ j, u j • ((D : ℝ)⁻¹ • intColumns A j)) - (D : ℝ)⁻¹ • intVector b)| := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using (hu.gradient_denominator A b v hD).nonzero_lower hne

end
end SPLP.Encoding
