/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowNoRefreshRows

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def unrefreshedTrialEvent {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  trialCondition F r P (refreshObservation F r w) ∧
    lastRefreshPosition (refreshObservation F r w).2.2 = none

theorem unrefreshedTrialEvent_found {depth n : ℕ} (F : Rows (Fin (n + 2))) (r : Fin (n + 1))
    (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin (n + 1) → Bool) × Bool × List (RevealedRefresh (n + 1))) → Prop)
    (w : BlockCoinIndex depth (n + 1) → Bool) (h : unrefreshedTrialEvent F r P w) : trialSearch F r w ≠ none := by
  obtain ⟨_, _, _, hrow, hfinish⟩ := trialEntry_counted_spec F r hF hr w h.1.2.1 h.1.2.2
  have hscan := deferredScan_no_refresh_top r F (blockWords w) h.2
  have hm : (0 : Fin (n + 2)) ∈ (trialEntry F r w).row (Fin.last (n + 1)) := by
    rw [hrow, hscan]
    exact hF.bottom_mem (Fin.last (n + 1))
  obtain ⟨k, H, hs⟩ := eligibleLower_exists_bottom (trialEntry F r w) _ hm hfinish
  change eligibleLower _ _ ≠ none
  rw [hs]
  exact Option.some_ne_none _

theorem unrefreshedTrialEvent_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (ht : trialCut F r w ≤ t.val) :
    unrefreshedTrialEvent F r P (FiniteCoins.flipAt w (t, false, Fin.last n)) ↔ unrefreshedTrialEvent F r P w := by
  unfold unrefreshedTrialEvent
  rw [refreshObservation_future_flip F r w t _ ht]

/-- The no-refresh branch has its stronger factor b, with actual
bottom-row preservation and adaptive-prefix invariance both proved. -/
theorem unrefreshed_trial_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (r : Fin (n + 1)) (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin (n + 1) → Bool) × Bool × List (RevealedRefresh (n + 1))) → Prop) :
    b * FiniteCoins.mass b (unrefreshedTrialEvent (depth := depth) F r P) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        unrefreshedTrialEvent F r P w ∧ chargedTrialUpdate F r w) := by
  have hp (w : BlockCoinIndex depth (n + 1) → Bool) (hw : unrefreshedTrialEvent F r P w) :
      unrefreshedTrialEvent F r P (FiniteCoins.selectedFlip (trialCoinIndex F r) w) := by
    have hs := unrefreshedTrialEvent_found F r hF hr P w hw
    exact (unrefreshedTrialEvent_future_flip F r P w (trialTime F r w) (trialTime_after_cut F r w hs)).mpr hw
  have hs (w : BlockCoinIndex depth (n + 1) → Bool) (hw : unrefreshedTrialEvent F r P w) :
      trialCoinIndex F r (FiniteCoins.selectedFlip (trialCoinIndex F r) w) = trialCoinIndex F r w :=
    trialCoinIndex_stable_on_found F r w (unrefreshedTrialEvent_found F r hF hr P w hw)
  rw [← FiniteCoins.mass_exposed_bit_local b _ _ hp hs]
  apply FiniteCoins.mass_mono hb hb1
  intro w hw
  have hf := unrefreshedTrialEvent_found F r hF hr P w hw.1
  have hu := (trialEntry_counted_spec F r hF hr w hw.1.1.2.1 hw.1.1.2.2).1
  have hm : (0 : Fin (n + 2)) ∈ (trialEntry F r w).row (Fin.last (n + 1)) := by
    have hrow := (trialEntry_counted_spec F r hF hr w hw.1.1.2.1 hw.1.1.2.2).2.2.2.1
    rw [hrow, deferredScan_no_refresh_top r F (blockWords w) hw.1.2]
    exact hF.bottom_mem (Fin.last (n + 1))
  exact ⟨hw.1, trialUpdate_actual F r w hu (trialUpdate_of_coin F r w hf hw.2),
    trialTime_in_interval_bottom F r hF hr w hw.1.1.2.1 hw.1.1.2.2 hm hf⟩

end
end SPLP.Window.Fresh
