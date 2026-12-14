/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLatestRefreshExposure

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Where the current stored bit came from: the initial row if no
refresh was observed, otherwise the marked coin of the latest refresh. -/
def markedSource {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (history : List (RevealedRefresh n)) : Prop :=
  match lastRefreshPosition history with
  | none => r.castSucc ∈ F.row (Fin.last n)
  | some k => ∃ w, ws[k]? = some w ∧ w (false, r.castSucc) = true

theorem refresh_marked_source {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (hz : F.gamma r.castSucc = 0) (w : BlockIndex n → Bool) :
    r.castSucc ∈ (topRefreshChoice F (blockWord w false)).row (Fin.last n) ↔
      if TopSelected F w then w (false, r.castSucc) = true else r.castSucc ∈ F.row (Fin.last n) := by
  by_cases ht : Fin.last n ∈ fixedSupport F (blockWord w false)
  · simpa [TopSelected, ht, blockWord] using topRefreshChoice_mem_zero F r hz (blockWord w false) ht
  · simp [TopSelected, topRefreshChoice, ht]

theorem retained_advance_top_row {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) ≠ ∅) :
    (advance (topRefreshChoice F (blockWord w false)) (retainedWord w) he).row (Fin.last n) =
      (topRefreshChoice F (blockWord w false)).row (Fin.last n) := by
  have hn : Fin.last n ∉ fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) :=
    retained_call_excludes_top F (blockWord w false) (fun i => blockWord w true i.castSucc)
  have hp : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≠ Fin.last n := by
    intro hh
    apply hn
    rw [← hh]
    exact pivot_mem _ _ he
  simp [advance, Rows.replace, hp.symm]

theorem markedSource_cons {n : ℕ} (r : Fin n) (F G : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool)) (history : List (RevealedRefresh n))
    (hm : r.castSucc ∈ G.row (Fin.last n) ↔
      if TopSelected F w then w (false, r.castSucc) = true else r.castSucc ∈ F.row (Fin.last n)) :
    markedSource r F (w :: ws) (observeRefresh r F w :: history) ↔ markedSource r G ws history := by
  cases ht : lastRefreshPosition history with
  | none =>
    by_cases hu : TopSelected F w <;>
      simpa [markedSource, lastRefreshPosition, ht, observeRefresh, hu] using hm.symm
  | some k => simp [markedSource, lastRefreshPosition, ht]

/-- The selected source is the actual current top-row membership, even
after many higher replacements and intervening top refreshes. -/
theorem deferredScan_marked_source {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (hz : F.gamma r.castSucc = 0) :
    r.castSucc ∈ (deferredScan r F ws).state.row (Fin.last n) ↔
      markedSource r F ws (deferredScan r F ws).history := by
  induction ws generalizing F with
  | nil => simp [deferredScan, markedSource, lastRefreshPosition]
  | cons w ws ih =>
    have hm := refresh_marked_source r F hz w
    have hz' := topRefreshChoice_zero F r hz (blockWord w false)
    by_cases he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅
    · rw [deferredScan_empty r F w ws he]
      simpa only [markedSource, lastRefreshPosition] using
        (markedSource_cons r F (topRefreshChoice F (blockWord w false)) w ws [] hm).symm
    · by_cases hle : pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) he ≤ r.castSucc
      · rw [deferredScan_stop r F w ws he hle]
        simpa only [markedSource, lastRefreshPosition] using
          (markedSource_cons r F (topRefreshChoice F (blockWord w false)) w ws [] hm).symm
      · rw [deferredScan_next r F w ws he hle]
        have hznext := advance_zero_above _ r hz' (retainedWord w) he (lt_of_not_ge hle)
        have hmnext : r.castSucc ∈ (advance (topRefreshChoice F (blockWord w false)) (retainedWord w) he).row (Fin.last n) ↔
            if TopSelected F w then w (false, r.castSucc) = true else r.castSucc ∈ F.row (Fin.last n) := by
          rw [retained_advance_top_row]
          exact hm
        exact (ih _ hznext).trans (markedSource_cons r F _ w ws _ hmnext).symm

theorem latestRefresh_stored_iff {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (w : BlockCoinIndex depth n → Bool)
    (hsome : lastRefreshPosition (deferredScan r F (blockWords w)).history ≠ none) :
    r.castSucc ∈ (deferredScan r F (blockWords w)).state.row (Fin.last n) ↔
      w (refreshBitIndex F r w) = true := by
  cases he : lastRefreshPosition (deferredScan r F (blockWords w)).history with
  | none => exact (hsome he).elim
  | some k =>
    have hk : k < depth + 1 := by
      have hh := latestRefresh_bound F r w
      simpa only [he, Option.getD_some] using hh
    have hi : latestRefreshIndex F r w = ⟨k, hk⟩ := by
      apply Fin.ext
      simp [latestRefreshIndex, he]
    have hw : (blockWords w)[k]? = some (fun p => w (⟨k, hk⟩, p)) := by
      simp only [blockWords, List.getElem?_ofFn, dif_pos hk]
    rw [deferredScan_marked_source r F (blockWords w) hz]
    simp only [markedSource, he, hw]
    simp [refreshBitIndex, hi]

/-- On the event that a refresh exists, the actual stored row bit has
the exact Bernoulli factor after conditioning on all revealed information.
The no-refresh event is excluded explicitly, not assigned a fictitious row. -/
theorem latestRefresh_stored_mass {depth n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      (P (refreshObservation F r w) ∧ lastRefreshPosition (deferredScan r F (blockWords w)).history ≠ none) ∧
        r.castSucc ∈ (deferredScan r F (blockWords w)).state.row (Fin.last n)) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
        P (refreshObservation F r w) ∧ lastRefreshPosition (deferredScan r F (blockWords w)).history ≠ none) := by
  calc
    _ = FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
        (P (refreshObservation F r w) ∧ lastRefreshPosition (deferredScan r F (blockWords w)).history ≠ none) ∧
          w (refreshBitIndex F r w) = true) := by
      apply FiniteCoins.mass_congr
      intro w
      constructor
      · rintro ⟨hp, hm⟩
        exact ⟨hp, (latestRefresh_stored_iff F r hz w hp.2).mp hm⟩
      · rintro ⟨hp, hm⟩
        exact ⟨hp, (latestRefresh_stored_iff F r hz w hp.2).mpr hm⟩
    _ = _ := latestRefresh_coin_mass b F r hz (fun obs => P obs ∧ lastRefreshPosition obs.2.2 ≠ none)

end
end SPLP.Window.Fresh
