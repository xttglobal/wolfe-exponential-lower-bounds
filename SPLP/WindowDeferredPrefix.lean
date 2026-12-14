/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowEligibleIntervalBound
import SPLP.FiniteLocalCoinExposure

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The scan reads precisely its recorded number of blocks. -/
theorem deferredScan_take {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) :
    deferredScan r F (ws.take (deferredScan r F ws).history.length) = deferredScan r F ws := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · rw [deferredScan_empty r F w ws he]
      change deferredScan r F [w] = _
      exact deferredScan_empty r F w [] he
    · by_cases hr : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · rw [deferredScan_stop r F w ws he hr]
        change deferredScan r F [w] = _
        exact deferredScan_stop r F w [] he hr
      · rw [deferredScan_next r F w ws he hr]
        change deferredScan r F ((w :: ws).take ((deferredScan r (advance _ _ he) ws).history.length + 1)) = _
        rw [List.take_succ_cons, deferredScan_next r F w _ he hr, ih]

theorem blockWords_take_future_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool)
    (a : ℕ) (t : Fin (depth + 1)) (p : BlockIndex n) (ht : a ≤ t.val) :
    (blockWords (FiniteCoins.flipAt w (t, p))).take a = (blockWords w).take a := by
  apply List.ext_getElem
  · simp only [List.length_take, blockWords, List.length_ofFn]
  · intro i hi hj
    have hh := hi
    rw [List.length_take] at hh
    have hia : i < a := (lt_min_iff.mp hh).1
    simp only [List.getElem_take, blockWords, List.getElem_ofFn]
    funext q
    apply FiniteCoins.flipAt_other
    intro he
    have hh := congrArg (fun x : BlockCoinIndex depth n => x.1.val) he
    change i = t.val at hh
    omega

def trialCut {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : ℕ :=
  lowerEffectiveLength r F.dropLast (lowerDrivingTape w)

theorem trialCut_eq_length {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : trialCut F r w = (deferredScan r F (blockWords w)).history.length := by
  have hmap : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
  rw [deferredScan_length_lower, hmap]
  rfl

theorem trialCut_first_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1)) :
    trialCut F r (FiniteCoins.flipAt w (t, false, j)) = trialCut F r w := by
  unfold trialCut
  rw [lowerDrivingTape_first_flip]

theorem trialCut_pos {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : 0 < trialCut F r w := by
  unfold trialCut lowerDrivingTape
  rw [List.ofFn_succ]
  unfold lowerEffectiveLength
  split_ifs <;> omega

theorem deferredScan_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1))
    (ht : trialCut F r w ≤ t.val) :
    deferredScan r F (blockWords (FiniteCoins.flipAt w (t, false, j))) = deferredScan r F (blockWords w) := by
  calc
    _ = deferredScan r F ((blockWords (FiniteCoins.flipAt w (t, false, j))).take
        (trialCut F r (FiniteCoins.flipAt w (t, false, j)))) := by
      rw [trialCut_eq_length, deferredScan_take]
    _ = deferredScan r F ((blockWords w).take (trialCut F r w)) := by
      rw [trialCut_first_flip, blockWords_take_future_flip w _ t _ ht]
    _ = _ := by rw [trialCut_eq_length, deferredScan_take]

theorem refreshObservation_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1))
    (ht : trialCut F r w ≤ t.val) :
    refreshObservation F r (FiniteCoins.flipAt w (t, false, j)) = refreshObservation F r w := by
  have htime : t.val ≠ 0 := by have := trialCut_pos F r w; omega
  have hinit : initialTopIndex depth n ≠ (t, false, j) := by
    intro he
    have hh := congrArg (fun p : BlockCoinIndex depth n => p.1.val) he
    exact htime hh.symm
  simp only [refreshObservation, lowerDrivingTape_first_flip,
    FiniteCoins.flipAt_other w _ _ hinit, deferredScan_future_flip F r w t j ht]

end
end SPLP.Window.Fresh
