/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinCoordinateLaw

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

theorem expectation_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) :
    expectation p (fun w => -f w) = -expectation p f := by
  unfold expectation
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem expectation_affine {ι : Type} [Fintype ι] [DecidableEq ι]
    (p a c : ℝ) (f g : (ι → Bool) → ℝ) :
    expectation p (fun w => a * f w + c * g w) = a * expectation p f + c * expectation p g := by
  unfold expectation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem expectation_comm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b p : ℝ) (f : (ι → Bool) → (κ → Bool) → ℝ) :
    expectation b (fun u => expectation p (fun v => f u v)) =
      expectation p (fun v => expectation b (fun u => f u v)) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  ring

def unitWordEquiv : Bool ≃ (Unit → Bool) where
  toFun B := fun _ => B
  invFun w := w ()
  left_inv B := rfl
  right_inv w := by funext i; cases i; rfl

theorem expectation_unit (b : ℝ) (f : (Unit → Bool) → ℝ) :
    expectation b f = (1 - b) * f (fun _ => false) + b * f (fun _ => true) := by
  unfold expectation
  rw [← unitWordEquiv.sum_comp]
  simp [unitWordEquiv, weight, bitWeight, Fintype.sum_bool, add_comm]

end
end SPLP.FiniteCoins
