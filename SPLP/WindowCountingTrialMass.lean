/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUnrefreshedTrialMass

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

theorem mass_prop_split {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (P Q : (ι → Bool) → Prop) :
    mass b P = mass b (fun w => P w ∧ Q w) + mass b (fun w => P w ∧ ¬Q w) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp, hq]

end
end SPLP.FiniteCoins

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Every counted first-effective lower coin has an actual later top
update with conditional probability at least b^2, given any event of the
whole lower tape, initial B and erased pre-trial history. Both refresh
branches and their adaptive selection invariance are proved here. -/
theorem counting_trial_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (r : Fin (n + 1)) (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin (n + 1) → Bool) × Bool × List (RevealedRefresh (n + 1))) → Prop) :
    b ^ 2 * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      trialCondition F r P (refreshObservation F r w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        trialCondition F r P (refreshObservation F r w) ∧ chargedTrialUpdate F r w) := by
  have hbase : FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      trialCondition F r P (refreshObservation F r w)) =
      FiniteCoins.mass b (refreshedTrialEvent (depth := depth) F r P) +
        FiniteCoins.mass b (unrefreshedTrialEvent (depth := depth) F r P) := by
    rw [FiniteCoins.mass_prop_split b _
      (fun w => lastRefreshPosition (refreshObservation F r w).2.2 ≠ none)]
    congr 1 <;> apply FiniteCoins.mass_congr <;> intro w <;>
      simp only [refreshedTrialEvent, unrefreshedTrialEvent, not_not]
  have hsuccess : FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      trialCondition F r P (refreshObservation F r w) ∧ chargedTrialUpdate F r w) =
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => refreshedTrialEvent F r P w ∧ chargedTrialUpdate F r w) +
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => unrefreshedTrialEvent F r P w ∧ chargedTrialUpdate F r w) := by
    rw [FiniteCoins.mass_prop_split b _ (fun w => lastRefreshPosition (refreshObservation F r w).2.2 ≠ none)]
    congr 1 <;> apply FiniteCoins.mass_congr <;> intro w <;>
      simp only [refreshedTrialEvent, unrefreshedTrialEvent, not_not] <;> tauto
  have hsq : b ^ 2 ≤ b := by nlinarith
  have hsmall := mul_le_mul_of_nonneg_right hsq
    (FiniteCoins.mass_nonneg hb hb1 (unrefreshedTrialEvent (depth := depth) F r P))
  rw [hbase, mul_add, hsuccess]
  exact add_le_add (refreshed_trial_update_mass hb hb1 F r hF hr P)
    (hsmall.trans (unrefreshed_trial_update_mass hb hb1 F r hF hr P))

end
end SPLP.Window.Fresh
