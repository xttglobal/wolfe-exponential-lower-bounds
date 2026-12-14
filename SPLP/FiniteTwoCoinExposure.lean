/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinExposure

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A second distinct flip preserves the first selected bit when it
also preserves the index of that first selection. -/
theorem selectedBit_other_flip (first second : (ι → Bool) → ι)
    (hindex : ∀ w, first (selectedFlip second w) = first w)
    (hne : ∀ w, first w ≠ second w) (w : ι → Bool) :
    selectedBit first (selectedFlip second w) = selectedBit first w := by
  unfold selectedBit
  rw [hindex w]
  exact flipAt_other w (second w) (first w) (hne w)

/-- Two unexamined distinct coins have conditional counting probability
b^2. The deterministic noninterference conditions are explicit. -/
theorem mass_two_exposed (b : ℝ) (first second : (ι → Bool) → ι)
    (hfirst : StableSelection first) (hsecond : StableSelection second)
    (P : (ι → Bool) → Prop)
    (hPfirst : ∀ w, P (selectedFlip first w) ↔ P w)
    (hPsecond : ∀ w, P (selectedFlip second w) ↔ P w)
    (hindex : ∀ w, first (selectedFlip second w) = first w)
    (hne : ∀ w, first w ≠ second w) :
    mass b (fun w => (P w ∧ selectedBit first w = true) ∧ selectedBit second w = true) =
      b ^ 2 * mass b P := by
  have hinv (w : ι → Bool) :
      (P (selectedFlip second w) ∧ selectedBit first (selectedFlip second w) = true) ↔
        (P w ∧ selectedBit first w = true) := by
    rw [hPsecond w, selectedBit_other_flip first second hindex hne w]
  rw [mass_exposed_bit b second hsecond _ hinv, mass_exposed_bit b first hfirst P hPfirst]
  ring

theorem conditional_two_exposed (b : ℝ) (first second : (ι → Bool) → ι)
    (hfirst : StableSelection first) (hsecond : StableSelection second)
    (P : (ι → Bool) → Prop)
    (hPfirst : ∀ w, P (selectedFlip first w) ↔ P w)
    (hPsecond : ∀ w, P (selectedFlip second w) ↔ P w)
    (hindex : ∀ w, first (selectedFlip second w) = first w)
    (hne : ∀ w, first w ≠ second w) (hpos : 0 < mass b P) :
    mass b (fun w => (P w ∧ selectedBit first w = true) ∧ selectedBit second w = true) /
      mass b P = b ^ 2 := by
  rw [mass_two_exposed b first second hfirst hsecond P hPfirst hPsecond hindex hne]
  exact mul_div_cancel_right₀ (b ^ 2) (ne_of_gt hpos)

end
end SPLP.FiniteCoins
