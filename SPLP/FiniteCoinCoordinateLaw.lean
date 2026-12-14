/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinWordPairs

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def coordinateWords {α β : Type} (e : α ≃ β) : (α → Bool) ≃ (β → Bool) where
  toFun w := fun j => w (e.symm j)
  invFun w := fun i => w (e i)
  left_inv w := by funext i; simp
  right_inv w := by funext j; simp

/-- Changing the finite coordinate labels preserves every product-law
observable; the two index types need not be the same. -/
theorem expectation_coordinate_equiv {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : ℝ) (e : α ≃ β) (f : (α → Bool) → ℝ) :
    expectation p f = expectation p (fun w : β → Bool => f (fun i => w (e i))) := by
  unfold expectation
  calc
    _ = ∑ w : β → Bool, weight p (fun i => w (e i)) * f (fun i => w (e i)) :=
      ((coordinateWords e).symm.sum_comp (fun w => weight p w * f w)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hw : weight p (fun i => w (e i)) = weight p w :=
        e.prod_comp (fun j => bitWeight p (w j))
      rw [hw]

def sumWords {α β : Type} : ((Sum α β) → Bool) ≃ ((α → Bool) × (β → Bool)) where
  toFun w := (fun i => w (.inl i), fun j => w (.inr j))
  invFun w := Sum.elim w.1 w.2
  left_inv w := by funext i; cases i <;> rfl
  right_inv w := by cases w; rfl

theorem expectation_sum_coordinates {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : ℝ) (f : (Sum α β → Bool) → ℝ) :
    expectation p f = expectation p (fun u : α → Bool =>
      expectation p (fun v : β → Bool => f (Sum.elim u v))) := by
  apply expectation_split p sumWords
  intro u v
  change weight p (Sum.elim u v) = weight p u * weight p v
  simp only [weight, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end
end SPLP.FiniteCoins
