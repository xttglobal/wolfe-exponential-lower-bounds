/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBiasedCoins

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Flip the adaptively selected bit. -/
def selectedFlip (pick : (ι → Bool) → ι) (w : ι → Bool) : ι → Bool := flipAt w (pick w)

def selectedBit (pick : (ι → Bool) → ι) (w : ι → Bool) : Bool := w (pick w)

/-- Selection must not reveal the value of its selected bit. -/
def StableSelection (pick : (ι → Bool) → ι) : Prop :=
  ∀ w, pick (selectedFlip pick w) = pick w

theorem selectedFlip_twice (pick : (ι → Bool) → ι) (hs : StableSelection pick) (w : ι → Bool) :
    selectedFlip pick (selectedFlip pick w) = w := by
  change flipAt (selectedFlip pick w) (pick (selectedFlip pick w)) = w
  rw [hs w]
  exact flipAt_twice w (pick w)

def selectedFlipEquiv (pick : (ι → Bool) → ι) (hs : StableSelection pick) :
    (ι → Bool) ≃ (ι → Bool) where
  toFun := selectedFlip pick
  invFun := selectedFlip pick
  left_inv := selectedFlip_twice pick hs
  right_inv := selectedFlip_twice pick hs

theorem selectedBit_flip (pick : (ι → Bool) → ι) (hs : StableSelection pick) (w : ι → Bool) :
    selectedBit pick (selectedFlip pick w) = !(selectedBit pick w) := by
  change selectedFlip pick w (pick (selectedFlip pick w)) = !(w (pick w))
  rw [hs w]
  exact flipAt_self w (pick w)

/-- An event unchanged by flipping the unexamined selected bit receives
exactly a factor b when that bit is additionally required to count. -/
theorem mass_exposed_bit (b : ℝ) (pick : (ι → Bool) → ι) (hs : StableSelection pick)
    (P : (ι → Bool) → Prop) (hP : ∀ w, P (selectedFlip pick w) ↔ P w) :
    mass b (fun w => P w ∧ selectedBit pick w = true) = b * mass b P := by
  have hp (w : ι → Bool) :
      b * (if P (selectedFlip pick w) ∧ selectedBit pick (selectedFlip pick w) = false
        then weight b (selectedFlip pick w) else 0) =
      (1 - b) * (if P w ∧ selectedBit pick w = true then weight b w else 0) := by
    by_cases hw : P w
    · cases he : selectedBit pick w with
      | false => simp [hP w, selectedBit_flip pick hs w, he, hw]
      | true =>
        have hevent := (hP w).mpr hw
        have hbit : selectedBit pick (selectedFlip pick w) = false := by
          rw [selectedBit_flip pick hs w, he]
          rfl
        rw [if_pos ⟨hevent, hbit⟩, if_pos ⟨hw, rfl⟩]
        exact (weight_flip_balance b w (pick w) he).symm
    · simp [hP w, hw]
  have hsum := (selectedFlipEquiv pick hs).sum_comp
    (fun w => if P w ∧ selectedBit pick w = false then weight b w else 0)
  have hm (v : Bool) : mass b (fun w => P w ∧ selectedBit pick w = v) =
      ∑ w, if P w ∧ selectedBit pick w = v then weight b w else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : P w ∧ selectedBit pick w = v <;> simp [h]
  have hbalance : b * mass b (fun w => P w ∧ selectedBit pick w = false) =
      (1 - b) * mass b (fun w => P w ∧ selectedBit pick w = true) := by
    rw [hm false, hm true, ← hsum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => hp w)
  have hsplit := mass_bool_split b P (selectedBit pick)
  have hscaled := congrArg (fun x : ℝ => b * x) hsplit
  nlinarith only [hbalance, hscaled]

/-- Conditional Bernoulli law on every positive-mass revealed event.
The identity above also covers zero-mass events without a conditional ratio. -/
theorem conditional_exposed_bit (b : ℝ) (pick : (ι → Bool) → ι) (hs : StableSelection pick)
    (P : (ι → Bool) → Prop) (hP : ∀ w, P (selectedFlip pick w) ↔ P w)
    (hpos : 0 < mass b P) :
    mass b (fun w => P w ∧ selectedBit pick w = true) / mass b P = b := by
  rw [mass_exposed_bit b pick hs P hP]
  exact mul_div_cancel_right₀ b (ne_of_gt hpos)

theorem mass_exposed_observation {β : Type} (b : ℝ) (pick : (ι → Bool) → ι)
    (hs : StableSelection pick) (observe : (ι → Bool) → β)
    (ho : ∀ w, observe (selectedFlip pick w) = observe w) (v : β) :
    mass b (fun w => observe w = v ∧ selectedBit pick w = true) =
      b * mass b (fun w => observe w = v) := by
  apply mass_exposed_bit b pick hs
  intro w
  rw [ho w]

end
end SPLP.FiniteCoins
