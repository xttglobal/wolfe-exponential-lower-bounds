/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRefreshedTrialMass

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem noRefresh_head {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (history : List (RevealedRefresh n))
    (h : lastRefreshPosition (observeRefresh r F w :: history) = none) :
    topRefreshChoice F (blockWord w false) = F ∧ lastRefreshPosition history = none := by
  cases he : lastRefreshPosition history with
  | none =>
    by_cases ht : TopSelected F w
    · simp [lastRefreshPosition, he, observeRefresh, ht] at h
    · exact ⟨dif_neg ht, rfl⟩
  | some k => simp [lastRefreshPosition, he] at h

/-- If no top refresh has occurred, the entire stored top row, including
its bottom entry, is the original row. Higher lower replacements preserve it. -/
theorem deferredScan_no_refresh_top {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool))
    (hn : lastRefreshPosition (deferredScan r F ws).history = none) :
    (deferredScan r F ws).state.row (Fin.last n) = F.row (Fin.last n) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · rw [deferredScan_empty r F w ws he] at hn ⊢
      rw [(noRefresh_head r F w [] hn).1]
    · by_cases hr : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · rw [deferredScan_stop r F w ws he hr] at hn ⊢
        rw [(noRefresh_head r F w [] hn).1]
      · rw [deferredScan_next r F w ws he hr] at hn ⊢
        have hh := noRefresh_head r F w (deferredScan r (advance _ _ he) ws).history hn
        exact (ih _ hh.2).trans ((retained_advance_top_row F w he).trans
          (congrArg (fun G => G.row (Fin.last n)) hh.1))

end
end SPLP.Window.Fresh
