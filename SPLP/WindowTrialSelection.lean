/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDeferredPrefix

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The literal state after the first-effective lower block. -/
def trialEntry {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Rows (Fin (n + 1)) :=
  (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).terminal

def trialSearch {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Option (ℕ × Rows (Fin (n + 1))) :=
  eligibleLower (trialEntry F r w) ((lowerDrivingTape w).drop (trialCut F r w))

theorem trialSearch_bound {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (k : ℕ) (H : Rows (Fin (n + 1)))
    (hs : trialSearch F r w = some (k, H)) : trialCut F r w + k < depth + 1 := by
  have hh := (eligibleLower_spec _ _ k H hs).1
  have hlen : (lowerDrivingTape w).length = depth + 1 := List.length_ofFn
  rw [List.length_drop, hlen] at hh
  omega

def trialTimeVal {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : ℕ :=
  match trialSearch F r w with
  | none => 0
  | some p => trialCut F r w + p.1

theorem trialTimeVal_bound {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : trialTimeVal F r w < depth + 1 := by
  cases hs : trialSearch F r w with
  | none => simp [trialTimeVal, hs]
  | some p => simpa only [trialTimeVal, hs] using trialSearch_bound F r w p.1 p.2 hs

def trialTime {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Fin (depth + 1) :=
  ⟨trialTimeVal F r w, trialTimeVal_bound F r w⟩

def trialCoinIndex {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : BlockCoinIndex depth n :=
  (trialTime F r w, false, Fin.last n)

def trialSelectedState {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Rows (Fin (n + 1)) :=
  ((trialSearch F r w).map Prod.snd).getD F

def trialUpdate {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  trialSearch F r w ≠ none ∧ TopSelected (trialSelectedState F r w) (fun p => w (trialTime F r w, p))

theorem trialTime_after_cut {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (hs : trialSearch F r w ≠ none) :
    trialCut F r w ≤ (trialTime F r w).val := by
  cases he : trialSearch F r w with
  | none => exact (hs he).elim
  | some p => change trialCut F r w ≤ trialTimeVal F r w; simp [trialTimeVal, he]

theorem trialEntry_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1))
    (ht : trialCut F r w ≤ t.val) :
    trialEntry F r (FiniteCoins.flipAt w (t, false, j)) = trialEntry F r w := by
  unfold trialEntry
  rw [trialCut_first_flip, blockWords_take_future_flip w _ t _ ht]

theorem trialSearch_future_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1))
    (ht : trialCut F r w ≤ t.val) :
    trialSearch F r (FiniteCoins.flipAt w (t, false, j)) = trialSearch F r w := by
  unfold trialSearch
  rw [trialEntry_future_flip F r w t j ht, lowerDrivingTape_first_flip, trialCut_first_flip]

theorem trialCoinIndex_stable_on_found {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (hs : trialSearch F r w ≠ none) :
    trialCoinIndex F r (FiniteCoins.selectedFlip (trialCoinIndex F r) w) = trialCoinIndex F r w := by
  have ht := trialTime_after_cut F r w hs
  have hi : trialTime F r (FiniteCoins.flipAt w (trialTime F r w, false, Fin.last n)) = trialTime F r w := by
    apply Fin.ext
    change trialTimeVal F r _ = trialTimeVal F r w
    unfold trialTimeVal
    rw [trialSearch_future_flip F r w _ _ ht, trialCut_first_flip]
  change (trialTime F r (FiniteCoins.flipAt w (trialTime F r w, false, Fin.last n)), false, Fin.last n) =
    (trialTime F r w, false, Fin.last n)
  rw [hi]

theorem trialUpdate_of_coin {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) (hs : trialSearch F r w ≠ none)
    (hc : w (trialCoinIndex F r w) = true) : trialUpdate F r w := by
  refine ⟨hs, ?_⟩
  have hg : (trialSelectedState F r w).gamma (Fin.last n) ≤ 0 := by
    cases he : trialSearch F r w with
    | none => exact (hs he).elim
    | some p =>
      simpa only [trialSelectedState, he, Option.map_some, Option.getD_some] using
        (eligibleLower_spec _ _ p.1 p.2 he).2
  exact top_enters_of_eligible_counting _ _ hg hc

end
end SPLP.Window.Fresh
