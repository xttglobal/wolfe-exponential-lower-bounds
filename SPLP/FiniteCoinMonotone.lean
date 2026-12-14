/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteTailExpectation
import SPLP.FiniteBernoulliComparisonLaw

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

theorem expectation_mono {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f g : (ι → Bool) → ℝ) (h : ∀ w, f w ≤ g w) :
    expectation b f ≤ expectation b g := by
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (h w) (weight_nonneg hb hb1 w)

/-- Event-weighted comparison, without dividing by the event probability. -/
theorem event_expectation_ge_of_lower_tails
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b p : ℝ) (E : (ι → Bool) → Prop) (X : (ι → Bool) → ℕ) (Y : (κ → Bool) → ℕ)
    (htail : ∀ t : ℕ, mass b (fun w => E w ∧ X w < t) ≤ mass b E * mass p (fun v => Y v < t))
    (f : ℕ → ℝ) (hf : Monotone f) :
    mass b E * expectation p (fun v => f (Y v)) ≤
      expectation b (fun w => if E w then f (X w) else 0) := by
  let wgt := fun w : ι → Bool => if E w then weight b w else 0
  let vgt := fun v : κ → Bool => mass b E * weight p v
  have hm : (∑ w, wgt w) = ∑ v, vgt v := by
    simp only [vgt, ← Finset.mul_sum, sum_weight, mul_one]
    rfl
  have ht (t : ℕ) : (∑ w, if X w < t then wgt w else 0) ≤
      ∑ v, if Y v < t then vgt v else 0 := by
    have hl : (∑ w, if X w < t then wgt w else 0) = mass b (fun w => E w ∧ X w < t) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases he : E w <;> by_cases hx : X w < t <;> simp [wgt, he, hx]
    have hr : (∑ v, if Y v < t then vgt v else 0) = mass b E * mass p (fun v => Y v < t) := by
      simp only [mass]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hy : Y v < t <;> simp [vgt, hy, mass]
    rw [hl, hr]
    exact htail t
  have hh := FiniteLaw.expectation_ge_of_lower_tails wgt vgt X Y hm ht f hf
  have hl : (∑ v, vgt v * f (Y v)) = mass b E * expectation p (fun v => f (Y v)) := by
    simp only [vgt, expectation, Finset.mul_sum, mul_assoc]
  have hr : (∑ w, wgt w * f (X w)) = expectation b (fun w => if E w then f (X w) else 0) := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : E w <;> simp [wgt, he]
  rwa [hl, hr] at hh

end
end SPLP.FiniteCoins
