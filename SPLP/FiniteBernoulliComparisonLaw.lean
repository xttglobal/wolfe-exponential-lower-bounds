/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteSequentialBernoulli

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def consBit {m : ℕ} (v : Bool) (w : Fin m → Bool) : Fin (m + 1) → Bool := Fin.cases v w

def consBitEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ (Bool × (Fin m → Bool)) where
  toFun w := (w 0, fun i => w i.succ)
  invFun p := consBit p.1 p.2
  left_inv w := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by cases p; rfl

theorem weight_consBit (p : ℝ) {m : ℕ} (v : Bool) (w : Fin m → Bool) :
    weight p (consBit v w) = bitWeight p v * weight p w := by
  simp only [weight, Fin.prod_univ_succ, consBit, Fin.cases_zero, Fin.cases_succ]

theorem expectation_consBit (p : ℝ) (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ) :
    expectation p f = (1 - p) * expectation p (fun w => f (consBit false w)) +
      p * expectation p (fun w => f (consBit true w)) := by
  unfold expectation
  calc
    _ = ∑ z : Bool × (Fin m → Bool), weight p (consBit z.1 z.2) * f (consBit z.1 z.2) :=
      ((consBitEquiv m).symm.sum_comp (fun w => weight p w * f w)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [weight_consBit, bitWeight, Bool.false_eq_true, if_false, if_true]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

theorem mass_eq_expectation_indicator {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (E : (ι → Bool) → Prop) :
    mass p E = expectation p (fun w => if E w then 1 else 0) := by
  unfold mass expectation
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : E w <;> simp [he]

def wordCount {m : ℕ} (w : Fin m → Bool) : ℕ := ∑ i, (w i).toNat

theorem wordCount_consBit {m : ℕ} (v : Bool) (w : Fin m → Bool) :
    wordCount (consBit v w) = v.toNat + wordCount w := by
  simp only [wordCount, Fin.sum_univ_succ, consBit, Fin.cases_zero, Fin.cases_succ]

theorem mass_consBit (p : ℝ) (m : ℕ) (E : (Fin (m + 1) → Bool) → Prop) :
    mass p E = (1 - p) * mass p (fun w => E (consBit false w)) +
      p * mass p (fun w => E (consBit true w)) := by
  simpa only [mass_eq_expectation_indicator] using
    expectation_consBit p m (fun w => if E w then 1 else 0)

/-- The comparison recurrence is exactly the lower tail of m independent
Bernoulli(p) coordinates under the already normalized product-weight law. -/
theorem bernoulliBelow_product_law (p : ℝ) (m t : ℕ) :
    mass p (fun w : Fin m → Bool => wordCount w < t) = bernoulliBelow p m t := by
  induction m generalizing t with
  | zero =>
    by_cases ht : 0 < t <;>
      simp [mass_eq_expectation_indicator, wordCount, expectation_const, bernoulliBelow, ht]
  | succ m ih =>
    cases t with
    | zero => simp [mass, bernoulliBelow]
    | succ t =>
      rw [mass_consBit]
      have hf : mass p (fun w : Fin m → Bool => wordCount (consBit false w) < t + 1) =
          mass p (fun w : Fin m → Bool => wordCount w < t + 1) := by
        apply mass_congr
        intro w
        simp [wordCount_consBit]
      have ht : mass p (fun w : Fin m → Bool => wordCount (consBit true w) < t + 1) =
          mass p (fun w : Fin m → Bool => wordCount w < t) := by
        apply mass_congr
        intro w
        simp only [wordCount_consBit, Bool.toNat_true]
        omega
      rw [hf, ht, ih, ih]
      rfl

/-- Conditional finite stochastic comparison with the genuine independent
Bernoulli product law, expressed without conditional-probability division. -/
theorem sequential_binomial_comparison {ι : Type} [Fintype ι] [DecidableEq ι]
    (b p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (E : (ι → Bool) → Prop) (S : ℕ → (ι → Bool) → ℕ)
    (X : ℕ → (ι → Bool) → Bool)
    (hzero : ∀ w, E w → S 0 w = 0)
    (m : ℕ)
    (hstep : ∀ i, i < m → ∀ w, E w → S (i + 1) w = S i w + if X i w then 1 else 0)
    (hexpose : ∀ i, i < m → ∀ t, p * mass b (fun w => E w ∧ S i w = t) ≤
      mass b (fun w => (E w ∧ S i w = t) ∧ X i w = true)) (t : ℕ) :
    mass b (fun w => E w ∧ S m w < t) ≤
      mass b E * mass p (fun v : Fin m → Bool => wordCount v < t) := by
  rw [bernoulliBelow_product_law]
  exact sequential_below_le b p hp hp1 E S X hzero m hstep hexpose t

end
end SPLP.FiniteCoins
