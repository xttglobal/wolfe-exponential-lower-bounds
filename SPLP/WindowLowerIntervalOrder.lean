/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRecordedDecisions

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- A higher threshold is reached no later, including on exhausted tapes. -/
theorem lowerEffectiveLength_antitone {n : ℕ} (r s : Fin n) (hsr : s ≤ r)
    (F : Rows (Fin n)) (tape : List (Fin n → Bool)) :
    lowerEffectiveLength r F tape ≤ lowerEffectiveLength s F tape := by
  induction tape generalizing F with
  | nil => rfl
  | cons τ tape ih =>
    by_cases he : fixedSupport F τ = ∅
    · simp only [lowerEffectiveLength, dif_pos he, le_refl]
    · by_cases hr : pivot F τ he ≤ r
      · rw [lowerEffectiveLength, dif_neg he, if_pos hr]
        rw [lowerEffectiveLength, dif_neg he]
        split_ifs <;> omega
      · have hs : ¬ pivot F τ he ≤ s := fun h => hr (h.trans hsr)
        rw [lowerEffectiveLength_higher r F τ tape he (lt_of_not_ge hr),
          lowerEffectiveLength_higher s F τ tape he (lt_of_not_ge hs)]
        exact Nat.add_le_add_right (ih _) 1

/-- Split a lower tape after its first effective call at r. If that call
counts at r, every smaller threshold is still strictly ahead. -/
theorem lowerEffectiveLength_counted_split {n : ℕ} (r s : Fin n) (hsr : s < r)
    (F : Rows (Fin n)) (tape : List (Fin n → Bool))
    (hc : firstCountsAt r (runTape F tape).pivots = true) :
    lowerEffectiveLength s F tape = lowerEffectiveLength r F tape +
      lowerEffectiveLength s (runTape F (tape.take (lowerEffectiveLength r F tape))).terminal
        (tape.drop (lowerEffectiveLength r F tape)) := by
  induction tape generalizing F with
  | nil => simp [runTape, firstCountsAt] at hc
  | cons τ tape ih =>
    by_cases he : fixedSupport F τ = ∅
    · simp [runTape, he, firstCountsAt] at hc
    · by_cases hr : pivot F τ he ≤ r
      · have hp : pivot F τ he = r := by
          simpa only [runTape, dif_neg he, firstCountsAt, if_pos hr, decide_eq_true_eq] using hc
        have hs : s < pivot F τ he := by rwa [hp]
        rw [lowerEffectiveLength_higher s F τ tape he hs]
        rw [lowerEffectiveLength, dif_neg he, if_pos hr]
        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          runTape, dif_neg he]
        omega
      · have hs : s < pivot F τ he := hsr.trans (lt_of_not_ge hr)
        have ht : firstCountsAt r (runTape (advance F τ he) tape).pivots = true := by
          simpa only [runTape, dif_neg he, firstCountsAt, if_neg hr] using hc
        rw [lowerEffectiveLength_higher r F τ tape he (lt_of_not_ge hr),
          lowerEffectiveLength_higher s F τ tape he hs]
        simp only [List.take_succ_cons, List.drop_succ_cons, runTape, dif_neg he]
        have hh := ih (advance F τ he) ht
        omega

/-- The endpoint of the charged interval, computed from lower data alone. -/
def lowerTrialEnd {n : ℕ} (r : Fin n) (F : Rows (Fin n)) (tape : List (Fin n → Bool)) : ℕ :=
  lowerEffectiveLength r F tape +
    lowerEffectiveLength r (runTape F (tape.take (lowerEffectiveLength r F tape))).terminal
      (tape.drop (lowerEffectiveLength r F tape))

theorem lowerTrialEnd_before_next {n : ℕ} (r s : Fin n) (hsr : s < r)
    (F : Rows (Fin n)) (tape : List (Fin n → Bool))
    (hc : firstCountsAt r (runTape F tape).pivots = true) :
    lowerTrialEnd r F tape ≤ lowerEffectiveLength s F tape := by
  rw [lowerEffectiveLength_counted_split r s hsr F tape hc]
  exact Nat.add_le_add_left (lowerEffectiveLength_antitone r s hsr.le _ _) _

theorem trialEntry_dropLast {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) :
    (trialEntry F r w).dropLast =
      (runTape F.dropLast ((lowerDrivingTape w).take (trialCut F r w))).terminal := by
  have hh := congrArg Result.terminal
    (lowerFirstBlocks_prefix_dropLast F (blockWords w) (trialCut F r w))
  change (trialEntry F r w).dropLast =
    (runTape F.dropLast (((blockWords w).map lowerWord).take (trialCut F r w))).terminal at hh
  have hm : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
  rwa [hm] at hh

theorem lowerTrialEnd_eq {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) :
    lowerTrialEnd r F.dropLast (lowerDrivingTape w) = trialCut F r w +
      lowerEffectiveLength r (trialEntry F r w).dropLast
        ((lowerDrivingTape w).drop (trialCut F r w)) := by
  rw [trialEntry_dropLast]
  rfl

end
end SPLP.Window.Fresh
