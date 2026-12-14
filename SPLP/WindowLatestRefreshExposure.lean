/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDeferredFlip

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def lastRefreshPosition {n : ℕ} : List (RevealedRefresh n) → Option ℕ
  | [] => none
  | obs :: rest =>
      match lastRefreshPosition rest with
      | some k => some (k + 1)
      | none => if obs.2.2 then some 0 else none

theorem lastRefreshPosition_lt {n : ℕ} (history : List (RevealedRefresh n)) (k : ℕ)
    (h : lastRefreshPosition history = some k) : k < history.length := by
  induction history generalizing k with
  | nil => simp [lastRefreshPosition] at h
  | cons obs rest ih =>
    cases ht : lastRefreshPosition rest with
    | none =>
      cases hb : obs.2.2 <;> simp [lastRefreshPosition, ht, hb] at h
      subst k
      simp
    | some j =>
      have hj := ih j ht
      simp only [lastRefreshPosition, ht, Option.some.injEq] at h
      simp only [List.length_cons]
      omega

theorem latestRefresh_bound {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) :
    (lastRefreshPosition (deferredScan r F (blockWords w)).history).getD 0 < depth + 1 := by
  have hlen : (deferredScan r F (blockWords w)).history.length ≤ depth + 1 := by
    calc
      _ ≤ (blockWords w).length := deferredScan_length_le r F (blockWords w)
      _ = depth + 1 := List.length_ofFn
  cases he : lastRefreshPosition (deferredScan r F (blockWords w)).history with
  | none => simp
  | some k =>
    have hk := lastRefreshPosition_lt _ k he
    simp only [Option.getD_some]
    omega

/-- The actual latest observed refresh index; zero is used only on the
separate no-refresh event. Its bound is proved from the literal scan. -/
def latestRefreshIndex {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Fin (depth + 1) :=
  ⟨(lastRefreshPosition (deferredScan r F (blockWords w)).history).getD 0, latestRefresh_bound F r w⟩

theorem latestRefreshIndex_marked_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) :
    latestRefreshIndex F r (FiniteCoins.flipAt w (t, false, r.castSucc)) = latestRefreshIndex F r w := by
  apply Fin.ext
  change (lastRefreshPosition _).getD 0 = (lastRefreshPosition _).getD 0
  rw [deferredHistory_marked_flip F r hz w t]

def refreshBitIndex {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : BlockCoinIndex depth n :=
  (latestRefreshIndex F r w, false, r.castSucc)

theorem refreshBitIndex_stable {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) : FiniteCoins.StableSelection (refreshBitIndex (depth := depth) F r) := by
  intro w
  change (latestRefreshIndex F r (FiniteCoins.flipAt w (latestRefreshIndex F r w, false, r.castSucc)), false, r.castSucc) =
    (latestRefreshIndex F r w, false, r.castSucc)
  rw [latestRefreshIndex_marked_flip F r hz]

/-- All lower future words, the initial top coin, and the complete
revealed pre-effective history may be conditioned upon together. -/
def refreshObservation {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : List (Fin n → Bool) × Bool × List (RevealedRefresh n) :=
  (lowerDrivingTape w, w (initialTopIndex depth n), (deferredScan r F (blockWords w)).history)

theorem refreshObservation_flip {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (w : BlockCoinIndex depth n → Bool) :
    refreshObservation F r (FiniteCoins.selectedFlip (refreshBitIndex F r) w) = refreshObservation F r w := by
  simp only [refreshObservation, FiniteCoins.selectedFlip, refreshBitIndex,
    lowerDrivingTape_marked_flip, initialTop_marked_flip, deferredHistory_marked_flip F r hz]

/-- Exact conditional Bernoulli factor for the adaptively selected
latest-refresh coin. Selection and observation stability are proved here.
On the no-refresh event this refers only to the explicit unused fallback. -/
theorem latestRefresh_coin_mass {depth n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0)
    (P : (List (Fin n → Bool) × Bool × List (RevealedRefresh n)) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      P (refreshObservation F r w) ∧ w (refreshBitIndex F r w) = true) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (refreshObservation F r w)) := by
  apply FiniteCoins.mass_exposed_bit b (refreshBitIndex F r) (refreshBitIndex_stable F r hz)
  intro w
  rw [refreshObservation_flip F r hz]

end
end SPLP.Window.Fresh
