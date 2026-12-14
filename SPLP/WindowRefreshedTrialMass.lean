/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTrialInterval

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def trialCondition {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (obs : List (Fin n → Bool) × Bool × List (RevealedRefresh n)) : Prop :=
  P obs ∧ firstCountsAt r (runTape F.dropLast obs.1).pivots = true ∧
    (runTape F.dropLast obs.1).finished = true

def refreshedTrialEvent {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  trialCondition F r P (refreshObservation F r w) ∧
    lastRefreshPosition (refreshObservation F r w).2.2 ≠ none

def refreshedStoredEvent {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  refreshedTrialEvent F r P w ∧ r.castSucc ∈ (deferredScan r F (blockWords w)).state.row (Fin.last n)

theorem refreshedStoredEvent_found {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) (h : refreshedStoredEvent F r P w) : trialSearch F r w ≠ none :=
  trialSearch_found_of_counted F r hF hr w h.1.1.2.1 h.1.1.2.2 h.2

theorem refreshedStoredEvent_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1))
    (ht : trialCut F r w ≤ t.val) :
    refreshedStoredEvent F r P (FiniteCoins.flipAt w (t, false, Fin.last n)) ↔ refreshedStoredEvent F r P w := by
  unfold refreshedStoredEvent refreshedTrialEvent
  rw [refreshObservation_future_flip F r w t _ ht, deferredScan_future_flip F r w t _ ht]

theorem refreshedStoredEvent_mass {depth n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop) :
    FiniteCoins.mass b (refreshedStoredEvent (depth := depth) F r P) =
      b * FiniteCoins.mass b (refreshedTrialEvent (depth := depth) F r P) := by
  have hz : F.gamma r.castSucc = 0 := by rw [hF r.castSucc]; simp [hr]
  exact latestRefresh_stored_mass b F r hz (trialCondition F r P)

/-- Refreshed counting trials have the actual conditional b^2 update
bound on every event of the complete lower tape, initial B, and erased
pre-trial history. Both adaptive selections are discharged by actual
execution and future-prefix locality, with no fresh-suffix assumption. -/
theorem refreshed_trial_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 1))) (r : Fin n) (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop) :
    b ^ 2 * FiniteCoins.mass b (refreshedTrialEvent (depth := depth) F r P) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
        refreshedTrialEvent F r P w ∧ chargedTrialUpdate F r w) := by
  have hp (w : BlockCoinIndex depth n → Bool) (hw : refreshedStoredEvent F r P w) :
      refreshedStoredEvent F r P (FiniteCoins.selectedFlip (trialCoinIndex F r) w) := by
    have hs := refreshedStoredEvent_found F r hF hr P w hw
    exact (refreshedStoredEvent_future_flip F r P w (trialTime F r w) (trialTime_after_cut F r w hs)).mpr hw
  have hs (w : BlockCoinIndex depth n → Bool) (hw : refreshedStoredEvent F r P w) :
      trialCoinIndex F r (FiniteCoins.selectedFlip (trialCoinIndex F r) w) = trialCoinIndex F r w :=
    trialCoinIndex_stable_on_found F r w (refreshedStoredEvent_found F r hF hr P w hw)
  calc
    _ = b * FiniteCoins.mass b (refreshedStoredEvent (depth := depth) F r P) := by
      rw [refreshedStoredEvent_mass b F r hF hr P]
      ring
    _ = FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
        refreshedStoredEvent F r P w ∧ FiniteCoins.selectedBit (trialCoinIndex F r) w = true) :=
      (FiniteCoins.mass_exposed_bit_local b _ _ hp hs).symm
    _ ≤ _ := by
      apply FiniteCoins.mass_mono hb hb1
      intro w hw
      have hf := refreshedStoredEvent_found F r hF hr P w hw.1
      have hu := (trialEntry_counted_spec F r hF hr w hw.1.1.1.2.1 hw.1.1.1.2.2).1
      exact ⟨hw.1.1, trialUpdate_actual F r w hu (trialUpdate_of_coin F r w hf hw.2),
        trialTime_in_interval_marked F r hF hr w hw.1.1.1.2.1 hw.1.1.1.2.2 hw.1.2 hf⟩

end
end SPLP.Window.Fresh
