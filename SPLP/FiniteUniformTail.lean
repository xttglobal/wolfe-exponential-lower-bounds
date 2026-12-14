/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteUniform

namespace SPLP.FiniteUniform
noncomputable section
open scoped Classical

theorem mean_const_mul {α : Type} [Fintype α] (r : ℝ) (f : α → ℝ) :
    mean (fun x => r * f x) = r * mean f := by
  simp only [mean, ← Finset.mul_sum]
  ring

theorem mean_div_const {α : Type} [Fintype α] (f : α → ℝ) (s : ℝ) :
    mean (fun x => f x / s) = mean f / s := by
  simp only [mean, ← Finset.sum_div]
  ring

theorem probability_mono {α : Type} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : probability P ≤ probability Q := by
  apply mean_mono
  intro x
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [if_neg hp]
    split_ifs <;> norm_num

theorem probability_not {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    probability (fun x => ¬P x) = 1 - probability P := by
  have he (x : α) : (if P x then (0 : ℝ) else 1) + (if P x then 1 else 0) = 1 := by
    by_cases h : P x <;> simp [h]
  have hh := mean_add (fun x => if P x then (0 : ℝ) else 1) (fun x => if P x then 1 else 0)
  simp_rw [he] at hh
  rw [mean_const] at hh
  have hp : probability (fun x => ¬P x) = mean (fun x => if P x then (0 : ℝ) else 1) := by
    unfold probability
    apply congrArg mean
    funext x
    by_cases h : P x <;> simp [h]
  rw [hp]
  unfold probability
  linarith

/-- Finite Markov inequality for any event on which a nonnegative observable
exceeds a positive threshold. -/
theorem markov_event {α : Type} [Fintype α] (X : α → ℝ) (P : α → Prop)
    {s : ℝ} (hs : 0 < s) (hX : ∀ x, 0 ≤ X x) (hP : ∀ x, P x → s ≤ X x) :
    probability P ≤ mean X / s := by
  have hh : probability P ≤ mean (fun x => X x / s) := by
    apply mean_mono
    intro x
    by_cases hp : P x
    · simp only [if_pos hp]
      exact (le_div_iff₀ hs).mpr (by simpa using hP x hp)
    · simp only [if_neg hp]
      exact div_nonneg (hX x) hs.le
  rwa [mean_div_const] at hh

end
end SPLP.FiniteUniform
