/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLowerIntervalOrder

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem trialTime_unfinished {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool)
    (hu : (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).finished = false)
    (hs : trialSearch F r w ≠ none) :
    (runBlocks lowerFirstBlock F ((blockWords w).take (trialTime F r w).val)).finished = false := by
  cases he : trialSearch F r w with
  | none => exact (hs he).elim
  | some p =>
    have hm : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
    have hv : eligibleLower (trialEntry F r w)
        (((blockWords w).drop (trialCut F r w)).map lowerWord) = some p := by
      rw [List.map_drop, hm]
      exact he
    have hh := (eligibleLower_actual_prefix (trialEntry F r w) _ p.1 p.2 hv).2
    change (runBlocks lowerFirstBlock F ((blockWords w).take (trialTimeVal F r w))).finished = false
    rw [trialTimeVal, he, List.take_add, runBlocks_append]
    simpa only [Result.join, hu, Bool.false_eq_true, if_false, trialEntry] using hh

/-- Success means at least one actual top update inside the assigned
interval. This coarser event is readable from subsequent decision histories. -/
def intervalTrialUpdate {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  executedIntervalUpdate F (blockWords w) (trialCut F r w)
    (lowerTrialEnd r F.dropLast (lowerDrivingTape w))

theorem chargedTrialUpdate_interval {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool)
    (hu : (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).finished = false)
    (h : chargedTrialUpdate F r w) : intervalTrialUpdate F r w := by
  have hw : (trialTime F r w).val < (blockWords w).length := by
    simpa only [blockWords, List.length_ofFn] using (trialTime F r w).isLt
  refine ⟨(trialTime F r w).val, trialTime_after_cut F r w h.1.1, ?_,
    trialTime_unfinished F r w hu h.1.1, hw, ?_⟩
  · rw [lowerTrialEnd_eq]
    exact h.2
  · simpa only [blockWords, List.getElem_ofFn] using h.1.2

theorem interval_trial_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (r : Fin (n + 1)) (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (P : (List (Fin (n + 1) → Bool) × Bool × List (RevealedRefresh (n + 1))) → Prop) :
    b ^ 2 * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      trialCondition F r P (refreshObservation F r w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        trialCondition F r P (refreshObservation F r w) ∧ intervalTrialUpdate F r w) := by
  apply (counting_trial_update_mass hb hb1 F r hF hr P).trans
  apply FiniteCoins.mass_mono hb hb1
  intro w hw
  exact ⟨hw.1, chargedTrialUpdate_interval F r w
    (trialEntry_counted_spec F r hF hr w hw.1.2.1 hw.1.2.2).1 hw.2⟩

/-- Read an earlier interval from a later erased observation. Both
endpoints are functions of the full lower tape supplied by that observation. -/
def priorTrialObservation {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (obs : List (Fin n → Bool) × Bool × List (RevealedRefresh n)) : Prop :=
  recordedIntervalUpdate obs.2.2 (lowerEffectiveLength r F.dropLast obs.1)
    (lowerTrialEnd r F.dropLast obs.1)

theorem intervalTrialUpdate_observed {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (r s : Fin n) (hsr : s < r) (w : BlockCoinIndex depth n → Bool)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true) :
    intervalTrialUpdate F r w ↔ priorTrialObservation F r (refreshObservation F s w) := by
  have he : lowerTrialEnd r F.dropLast (lowerDrivingTape w) ≤
      (deferredScan s F (blockWords w)).history.length := by
    rw [← trialCut_eq_length]
    exact lowerTrialEnd_before_next r s hsr F.dropLast (lowerDrivingTape w) hc
  exact (recordedIntervalUpdate_iff s F (blockWords w)
    (trialCut F r w) (lowerTrialEnd r F.dropLast (lowerDrivingTape w)) he).symm

/-- The concrete outcomes of all higher counted trials, with false at
coordinates that are not earlier counted trials. -/
def earlierIntervalOutcomes {depth n : ℕ} (F : Rows (Fin (n + 1))) (s : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Fin n → Bool := fun r =>
  decide (s < r ∧ firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true ∧
    intervalTrialUpdate F r w)

def recordedEarlierOutcomes {n : ℕ} (F : Rows (Fin (n + 1))) (s : Fin n)
    (obs : List (Fin n → Bool) × Bool × List (RevealedRefresh n)) : Fin n → Bool := fun r =>
  decide (s < r ∧ firstCountsAt r (runTape F.dropLast obs.1).pivots = true ∧
    priorTrialObservation F r obs)

/-- Earlier outcomes, not just individual top decisions, factor through
the exact erased observation used by the adaptive single-trial theorem. -/
theorem earlierIntervalOutcomes_recorded {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (s : Fin n) (w : BlockCoinIndex depth n → Bool) :
    earlierIntervalOutcomes F s w = recordedEarlierOutcomes F s (refreshObservation F s w) := by
  funext r
  by_cases hsr : s < r
  · by_cases hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true
    · have hh := intervalTrialUpdate_observed F r s hsr w hc
      simp only [earlierIntervalOutcomes, recordedEarlierOutcomes, refreshObservation,
        hsr, hc, true_and] at ⊢
      exact congrArg (fun p : Prop => decide p) (propext hh)
    · simp [earlierIntervalOutcomes, recordedEarlierOutcomes, refreshObservation, hc]
  · simp [earlierIntervalOutcomes, recordedEarlierOutcomes, hsr]

/-- The conditional b^2 bound permits arbitrary predicates of all actual
earlier interval outcomes, while retaining the entire lower tape and B. -/
theorem interval_trial_with_prior_outcomes_mass {depth n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (s : Fin (n + 1))
    (hF : NaturalGamma F) (hs : s.val ≠ 0)
    (Q : (List (Fin (n + 1) → Bool) × Bool) → Prop)
    (R : (Fin (n + 1) → Bool) → Prop) :
    b ^ 2 * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      (Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ R (earlierIntervalOutcomes F s w)) ∧
      firstCountsAt s (runTape F.dropLast (lowerDrivingTape w)).pivots = true ∧
      (runTape F.dropLast (lowerDrivingTape w)).finished = true) ≤
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      ((Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ R (earlierIntervalOutcomes F s w)) ∧
      firstCountsAt s (runTape F.dropLast (lowerDrivingTape w)).pivots = true ∧
      (runTape F.dropLast (lowerDrivingTape w)).finished = true) ∧ intervalTrialUpdate F s w) := by
  have hh := interval_trial_update_mass (depth := depth) hb hb1 F s hF hs
    (fun obs => Q (obs.1, obs.2.1) ∧ R (recordedEarlierOutcomes F s obs))
  simp only [trialCondition, ← earlierIntervalOutcomes_recorded] at hh
  simpa only [refreshObservation] using hh

end
end SPLP.Window.Fresh
