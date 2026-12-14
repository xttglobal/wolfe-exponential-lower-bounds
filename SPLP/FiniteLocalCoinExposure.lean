/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinExposure

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Flip the chosen bit only on the event where it is actually selected. -/
def localFlip (P : (ι → Bool) → Prop) (pick : (ι → Bool) → ι) (w : ι → Bool) : ι → Bool :=
  if P w then selectedFlip pick w else w

theorem localFlip_event (P : (ι → Bool) → Prop) (pick : (ι → Bool) → ι)
    (hp : ∀ w, P w → P (selectedFlip pick w)) (w : ι → Bool) :
    P (localFlip P pick w) ↔ P w := by
  by_cases hw : P w
  · rw [localFlip, if_pos hw]
    exact iff_of_true (hp w hw) hw
  · simp only [localFlip, if_neg hw]

theorem localFlip_twice (P : (ι → Bool) → Prop) (pick : (ι → Bool) → ι)
    (hp : ∀ w, P w → P (selectedFlip pick w))
    (hs : ∀ w, P w → pick (selectedFlip pick w) = pick w) (w : ι → Bool) :
    localFlip P pick (localFlip P pick w) = w := by
  by_cases hw : P w
  · have he : localFlip P pick w = selectedFlip pick w := if_pos hw
    rw [he, localFlip, if_pos (hp w hw)]
    change flipAt (selectedFlip pick w) (pick (selectedFlip pick w)) = w
    rw [hs w hw]
    exact flipAt_twice w (pick w)
  · simp only [localFlip, if_neg hw]

def localFlipEquiv (P : (ι → Bool) → Prop) (pick : (ι → Bool) → ι)
    (hp : ∀ w, P w → P (selectedFlip pick w))
    (hs : ∀ w, P w → pick (selectedFlip pick w) = pick w) : (ι → Bool) ≃ (ι → Bool) where
  toFun := localFlip P pick
  invFun := localFlip P pick
  left_inv := localFlip_twice P pick hp hs
  right_inv := localFlip_twice P pick hp hs

/-- Exact exposure with invariance proved only on the real selection
event. No fictitious fallback selection is required outside that event. -/
theorem mass_exposed_bit_local (b : ℝ) (P : (ι → Bool) → Prop) (pick : (ι → Bool) → ι)
    (hp : ∀ w, P w → P (selectedFlip pick w))
    (hs : ∀ w, P w → pick (selectedFlip pick w) = pick w) :
    mass b (fun w => P w ∧ selectedBit pick w = true) = b * mass b P := by
  have hbit (w : ι → Bool) (hw : P w) :
      selectedBit pick (localFlip P pick w) = !(selectedBit pick w) := by
    rw [localFlip, if_pos hw]
    unfold selectedBit
    rw [hs w hw]
    exact flipAt_self w (pick w)
  have hbalance (w : ι → Bool) :
      b * (if P (localFlip P pick w) ∧ selectedBit pick (localFlip P pick w) = false
        then weight b (localFlip P pick w) else 0) =
      (1 - b) * (if P w ∧ selectedBit pick w = true then weight b w else 0) := by
    by_cases hw : P w
    · have hv := (localFlip_event P pick hp w).mpr hw
      cases hc : selectedBit pick w with
      | false => simp [hw, hv, hbit w hw, hc]
      | true =>
        have ht : selectedBit pick (localFlip P pick w) = false := by rw [hbit w hw, hc]; rfl
        rw [if_pos ⟨hv, ht⟩, if_pos ⟨hw, rfl⟩, localFlip, if_pos hw]
        exact (weight_flip_balance b w (pick w) hc).symm
    · have hv := (localFlip_event P pick hp w).not.mpr hw
      simp only [hw, hv, false_and, if_false, mul_zero]
  have hsum := (localFlipEquiv P pick hp hs).sum_comp
    (fun w => if P w ∧ selectedBit pick w = false then weight b w else 0)
  have hm (v : Bool) : mass b (fun w => P w ∧ selectedBit pick w = v) =
      ∑ w, if P w ∧ selectedBit pick w = v then weight b w else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : P w ∧ selectedBit pick w = v <;> simp [h]
  have he : b * mass b (fun w => P w ∧ selectedBit pick w = false) =
      (1 - b) * mass b (fun w => P w ∧ selectedBit pick w = true) := by
    rw [hm false, hm true, ← hsum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => hbalance w)
  have hsplit := mass_bool_split b P (selectedBit pick)
  have hscaled := congrArg (fun x : ℝ => b * x) hsplit
  nlinarith only [he, hscaled]

end
end SPLP.FiniteCoins
