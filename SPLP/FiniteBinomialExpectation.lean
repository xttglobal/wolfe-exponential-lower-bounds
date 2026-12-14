/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinMonotone

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def binomialExpectation (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  expectation p (fun w : Fin m → Bool => f (wordCount w))

theorem binomialExpectation_zero (p : ℝ) (f : ℕ → ℝ) :
    binomialExpectation p 0 f = f 0 := by
  simp [binomialExpectation, wordCount, expectation_const]

theorem binomialExpectation_const (p c : ℝ) (m : ℕ) :
    binomialExpectation p m (fun _ => c) = c := expectation_const p c

theorem binomialExpectation_succ (p : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    binomialExpectation p (m + 1) f =
      (1 - p) * binomialExpectation p m f +
        p * binomialExpectation p m (fun x => f (x + 1)) := by
  unfold binomialExpectation
  rw [expectation_consBit]
  simp only [wordCount_consBit, Bool.toNat_false, Bool.toNat_true, zero_add, Nat.add_comm 1]

theorem binomialExpectation_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (f g : ℕ → ℝ) (h : ∀ x, f x ≤ g x) :
    binomialExpectation p m f ≤ binomialExpectation p m g :=
  expectation_mono hp hp1 _ _ (fun w => h (wordCount w))

/-- Adding independent Bernoulli trials increases every increasing payoff. -/
theorem binomialExpectation_mono_trials {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) (hf : Monotone f) : Monotone (fun m => binomialExpectation p m f) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [binomialExpectation_succ]
  have hh := binomialExpectation_mono hp hp1 m f (fun x => f (x + 1))
    (fun x => hf (Nat.le_succ x))
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hh)]

end
end SPLP.FiniteCoins
