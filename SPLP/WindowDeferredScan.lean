/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowErasedRefreshView

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

structure DeferredResult (n : ℕ) where
  state : Rows (Fin (n + 1))
  history : List (RevealedRefresh n)

/-- Scan through higher lower-pivots only. In the first effective block,
include the optional top refresh and stop before executing the lower call. -/
def deferredScan {n : ℕ} (r : Fin n) :
    Rows (Fin (n + 1)) → List (BlockIndex n → Bool) → DeferredResult n
  | F, [] => ⟨F, []⟩
  | F, w :: ws =>
      let G := topRefreshChoice F (blockWord w false)
      let obs := observeRefresh r F w
      if he : fixedSupport G (retainedWord w) = ∅ then ⟨G, [obs]⟩
      else if pivot G (retainedWord w) he ≤ r.castSucc then ⟨G, [obs]⟩
      else
        let tail := deferredScan r (advance G (retainedWord w) he) ws
        ⟨tail.state, obs :: tail.history⟩

theorem deferredScan_empty {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
    (he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅) :
    deferredScan r F (w :: ws) =
      ⟨topRefreshChoice F (blockWord w false), [observeRefresh r F w]⟩ := by
  rw [deferredScan, dif_pos he]

theorem deferredScan_stop {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
    (he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) ≠ ∅)
    (hle : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc) :
    deferredScan r F (w :: ws) =
      ⟨topRefreshChoice F (blockWord w false), [observeRefresh r F w]⟩ := by
  rw [deferredScan, dif_neg he, if_pos hle]

theorem deferredScan_next {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
    (he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) ≠ ∅)
    (hle : ¬pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc) :
    deferredScan r F (w :: ws) =
      let tail := deferredScan r (advance (topRefreshChoice F (blockWord w false)) (retainedWord w) he) ws
      ⟨tail.state, observeRefresh r F w :: tail.history⟩ := by
  rw [deferredScan, dif_neg he, if_neg hle]

theorem deferredScan_zero {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (hz : F.gamma r.castSucc = 0) :
    (deferredScan r F ws).state.gamma r.castSucc = 0 := by
  induction ws generalizing F with
  | nil => exact hz
  | cons w ws ih =>
    have hg := topRefreshChoice_zero F r hz (blockWord w false)
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · rw [deferredScan, dif_pos he]
      exact hg
    · by_cases hle : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · rw [deferredScan, dif_neg he, if_pos hle]
        exact hg
      · rw [deferredScan, dif_neg he, if_neg hle]
        exact ih _ (advance_zero_above _ r hg _ he (lt_of_not_ge hle))

theorem deferredScan_length_le {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) : (deferredScan r F ws).history.length ≤ ws.length := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · rw [deferredScan, dif_pos he]
      simp
    · by_cases hle : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · rw [deferredScan, dif_neg he, if_pos hle]
        simp
      · rw [deferredScan, dif_neg he, if_neg hle]
        simpa only [List.length_cons] using Nat.add_le_add_right (ih _) 1

/-- Changing any number of fresh marked row bits before the first
effective call preserves the entire revealed history and the hidden-bit
relation on the current rows. All continuation decisions are literal. -/
theorem deferredScan_replay {n : ℕ} {r : Fin n}
    {ws vs : List (BlockIndex n → Bool)} (hw : List.Forall₂ (HiddenWordEq r) ws vs)
    {F G : Rows (Fin (n + 1))} (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) :
    (deferredScan r F ws).history = (deferredScan r G vs).history ∧
      TopBitEquivalent (deferredScan r F ws).state (deferredScan r G vs).state r := by
  induction hw generalizing F G with
  | nil => exact ⟨rfl, h⟩
  | @cons w v ws vs hword htail ih =>
    have hd := hword.retained
    have hr := h.refreshChoice hz (blockWord w false) (blockWord v false) hword.first
    have hz' := topRefreshChoice_zero F r hz (blockWord w false)
    have ho := observeRefresh_eq h hz hword
    have hs : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) =
        fixedSupport (topRefreshChoice G (blockWord v false)) (retainedWord v) := by
      rw [← hd]
      exact hr.support_eq hz' (retainedWord w)
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · have hg : fixedSupport (topRefreshChoice G (blockWord v false)) (retainedWord v) = ∅ := hs ▸ he
      rw [deferredScan_empty r F w ws he, deferredScan_empty r G v vs hg]
      exact ⟨congrArg (fun o => [o]) ho, hr⟩
    · have hg : fixedSupport (topRefreshChoice G (blockWord v false)) (retainedWord v) ≠ ∅ := hs ▸ he
      have hp : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he =
          pivot (topRefreshChoice G (blockWord v false)) (retainedWord v) hg := by
        revert hg
        rw [← hd]
        intro hg
        exact hidden_pivot_eq hr hz' _ he hg
      by_cases hle : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · have hlg : pivot (topRefreshChoice G (blockWord v false)) (retainedWord v) hg ≤ r.castSucc := hp ▸ hle
        rw [deferredScan_stop r F w ws he hle, deferredScan_stop r G v vs hg hlg]
        exact ⟨congrArg (fun o => [o]) ho, hr⟩
      · have hlg : ¬pivot (topRefreshChoice G (blockWord v false)) (retainedWord v) hg ≤ r.castSucc := hp ▸ hle
        have hnext : TopBitEquivalent
            (advance (topRefreshChoice F (blockWord w false)) (retainedWord w) he)
            (advance (topRefreshChoice G (blockWord v false)) (retainedWord v) hg) r := by
          clear hp hlg
          revert hg
          rw [← hd]
          intro hg
          exact hidden_advance hr hz' _ he hg
        have hzero := advance_zero_above _ r hz' (retainedWord w) he (lt_of_not_ge hle)
        obtain ⟨hh, heq⟩ := ih hnext hzero
        rw [deferredScan_next r F w ws he hle, deferredScan_next r G v vs hg hlg]
        exact ⟨congrArg₂ List.cons ho hh, heq⟩

end
end SPLP.Window.Fresh
