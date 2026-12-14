/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingOrderSymmetry
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace SPLP.FiniteUniform
noncomputable section
open scoped Classical

/-- Exact expectation for the uniform law on a finite sample space. -/
def mean {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

def probability {α : Type} [Fintype α] (P : α → Prop) : ℝ := mean (fun x => if P x then 1 else 0)

theorem probability_card {α : Type} [Fintype α] (P : α → Prop) :
    probability P = ((Finset.univ.filter P).card : ℝ) / Fintype.card α := by
  simp only [probability, mean, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem mean_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (r : ℝ) : mean (fun _ : α => r) = r := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hc]

theorem mean_add {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_sum {α ι : Type} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  simp only [mean, Finset.sum_div]
  rw [Finset.sum_comm]

/-- Product factorization for the uniform Boolean cube, proved by finite
distributivity rather than assumed probabilistic independence. -/
theorem mean_bit_product {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ) :
    mean (fun w : ι → Bool => ∏ i, f i (w i)) = ∏ i, (f i false + f i true) / 2 := by
  have hs : (∑ w : ι → Bool, ∏ i, f i (w i)) = ∏ i, (f i false + f i true) := by
    have hh := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f
    rw [Fintype.piFinset_univ] at hh
    simpa only [Fintype.sum_bool, add_comm] using hh
  rw [mean, hs, Finset.prod_div_distrib]
  simp [Fintype.card_fun]

end
end SPLP.FiniteUniform
