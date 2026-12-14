/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBiasedCoins

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weight_reindex (b : ℝ) (e : Equiv.Perm ι) (w : ι → Bool) :
    weight b (fun i => w (e i)) = weight b w :=
  Equiv.prod_comp e (fun i => bitWeight b (w i))

/-- Any proved weight-preserving bijection preserves every observable,
including state, recorded support and duration observables. -/
theorem expectation_equiv (b : ℝ) (e : (ι → Bool) ≃ (ι → Bool))
    (hw : ∀ w, weight b (e w) = weight b w) (f : (ι → Bool) → ℝ) :
    expectation b (fun w => f (e w)) = expectation b f := by
  unfold expectation
  calc
    _ = ∑ w, weight b (e w) * f (e w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hw w]
    _ = _ := e.sum_comp (fun w => weight b w * f w)

theorem mass_equiv (b : ℝ) (e : (ι → Bool) ≃ (ι → Bool))
    (hw : ∀ w, weight b (e w) = weight b w) (P : (ι → Bool) → Prop) :
    mass b (fun w => P (e w)) = mass b P := by
  unfold mass
  calc
    _ = ∑ w, if P (e w) then weight b (e w) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hp : P (e w) <;> simp [hp, hw w]
    _ = _ := e.sum_comp (fun w => if P w then weight b w else 0)

end
end SPLP.FiniteCoins
