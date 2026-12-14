/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteUniform

namespace SPLP.MatchingRandom
noncomputable section
open scoped Classical
open FiniteUniform

/-- The complete orientation vector of a uniform total order is uniform
on the Boolean cube. This identity holds for every real observable. -/
theorem orientation_uniform (k : ℕ) (g : (Fin k → Bool) → ℝ) :
    mean (fun σ : Orders k => g (orientation σ)) = mean g := by
  have hs : (Fintype.card (Orders k) : ℝ) * (∑ w, g w) =
      (Fintype.card (Fin k → Bool) : ℝ) * (∑ σ : Orders k, g (orientation σ)) := by
    calc
      _ = ∑ σ : Orders k, ∑ w : Fin k → Bool, g (orientation (flipOrder w σ)) := by
        simp only [sum_orientation_flips, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ w : Fin k → Bool, ∑ σ : Orders k, g (orientation (flipOrder w σ)) := Finset.sum_comm
      _ = _ := by simp only [sum_orders_flip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ho : (Fintype.card (Orders k) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff ho hw).mpr
  nlinarith only [hs]

theorem orientation_probability (k : ℕ) (P : (Fin k → Bool) → Prop) :
    probability (fun σ : Orders k => P (orientation σ)) = probability P :=
  orientation_uniform k (fun w => if P w then 1 else 0)

theorem orientation_product (k : ℕ) (f : Fin k → Bool → ℝ) :
    mean (fun σ : Orders k => ∏ i, f i (orientation σ i)) =
      ∏ i, (f i false + f i true) / 2 :=
  (orientation_uniform k (fun w => ∏ i, f i (w i))).trans (mean_bit_product f)

theorem orientation_atom (k : ℕ) (w : Fin k → Bool) :
    probability (fun σ : Orders k => orientation σ = w) = 1 / (2 : ℝ) ^ k := by
  rw [orientation_probability k (fun v => v = w)]
  unfold probability mean
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Arbitrary prescribed outcomes on any subset of pairs have exactly
the product of fair-bit probabilities: explicit joint independence. -/
theorem orientation_joint (k : ℕ) (S : Finset (Fin k)) (w : Fin k → Bool) :
    probability (fun σ : Orders k => ∀ i ∈ S, orientation σ i = w i) = (1 / 2 : ℝ) ^ S.card := by
  let f : Fin k → Bool → ℝ := fun i b => if i ∈ S then (if b = w i then 1 else 0) else 1
  have hprod (σ : Orders k) : (∏ i, f i (orientation σ i)) =
      if ∀ i ∈ S, orientation σ i = w i then 1 else 0 := by
    simp only [f, Fintype.prod_ite_mem, Finset.prod_boole]
    by_cases hh : ∀ i ∈ S, orientation σ i = w i <;> simp [hh]
  have he : probability (fun σ : Orders k => ∀ i ∈ S, orientation σ i = w i) =
      mean (fun σ : Orders k => ∏ i, f i (orientation σ i)) := by
    unfold probability
    apply congrArg mean
    funext σ
    rw [hprod]
    by_cases hh : ∀ i ∈ S, orientation σ i = w i <;> simp [hh]
  rw [he, orientation_product]
  have hf (i : Fin k) : (f i false + f i true) / 2 = if i ∈ S then (1 / 2 : ℝ) else 1 := by
    cases hw : w i <;> by_cases hi : i ∈ S <;> simp [f, hw, hi]
  simp_rw [hf]
  rw [Fintype.prod_ite_mem]
  simp

end
end SPLP.MatchingRandom
