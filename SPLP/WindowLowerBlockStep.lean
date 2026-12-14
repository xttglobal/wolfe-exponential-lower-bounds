/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLatestStoredBit

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def lowerWord {n : ℕ} (w : BlockIndex n → Bool) : Fin n → Bool :=
  fun i => blockWord w true i.castSucc

theorem retained_empty_lower {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) = ∅ ↔
      fixedSupport F.dropLast (lowerWord w) = ∅ :=
  retained_call_empty_iff F (blockWord w false) (lowerWord w)

theorem retained_pivot_lower {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅)
    (hu : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) ≠ ∅) :
    pivot (topRefreshChoice F (blockWord w false)) (retainedWord w) hu =
      (pivot F.dropLast (lowerWord w) hl).castSucc :=
  retained_call_pivot F (blockWord w false) (lowerWord w) hl hu

/-- The full state after this block's optional top update and nonempty
retained lower call. The nonemptiness proof is supplied by the lower process. -/
def blockAdvance {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅) : Rows (Fin (n + 1)) :=
  advance (topRefreshChoice F (blockWord w false)) (retainedWord w)
    ((retained_empty_lower F w).not.mpr hl)

theorem blockAdvance_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅) :
    (blockAdvance F w hl).dropLast = advance F.dropLast (lowerWord w) hl :=
  retained_call_advance F (blockWord w false) (lowerWord w) hl _

theorem blockAdvance_terminal {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅) :
    (blockOutcome (lowerFirstBlock F w)).terminal = blockAdvance F w hl :=
  retained_advance_terminal F w _

theorem blockOutcome_unfinished {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅) :
    (blockOutcome (lowerFirstBlock F w)).finished = false := by
  have hh := congrArg Result.finished (lowerFirstBlock_dropLast F w)
  change (blockOutcome (lowerFirstBlock F w)).finished =
    (runTape F.dropLast [lowerWord w]).finished at hh
  simpa only [runTape, dif_neg hl] using hh

/-- Effectiveness is read entirely from the lower support, with growth
included. These equations hide the scan's dependent branches from clients. -/
theorem deferredScan_effective {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
    (he : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r) :
    deferredScan r F (w :: ws) =
      ⟨topRefreshChoice F (blockWord w false), [observeRefresh r F w]⟩ := by
  by_cases hl : fixedSupport F.dropLast (lowerWord w) = ∅
  · exact deferredScan_empty r F w ws ((retained_empty_lower F w).mpr hl)
  · have hu := (retained_empty_lower F w).not.mpr hl
    apply deferredScan_stop r F w ws hu
    rw [retained_pivot_lower F w hl hu]
    exact he _ (pivot_mem _ _ hl)

theorem deferredScan_higher {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
    (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅)
    (hr : r < pivot F.dropLast (lowerWord w) hl) :
    deferredScan r F (w :: ws) =
      let tail := deferredScan r (blockAdvance F w hl) ws
      ⟨tail.state, observeRefresh r F w :: tail.history⟩ := by
  apply deferredScan_next r F w ws ((retained_empty_lower F w).not.mpr hl)
  rw [retained_pivot_lower F w hl]
  exact not_le_of_gt hr

theorem firstEffectiveCoin_effective {n : ℕ} (r : Fin n) (F : Rows (Fin n))
    (τ : Fin n → Bool) (tape : List (Fin n → Bool))
    (he : ∀ j ∈ fixedSupport F τ, j ≤ r) :
    firstEffectiveCoin r F (τ :: tape) = some (τ r) := by
  by_cases hl : fixedSupport F τ = ∅
  · rw [firstEffectiveCoin, dif_pos hl]
  · rw [firstEffectiveCoin, dif_neg hl, if_pos (he _ (pivot_mem _ _ hl))]

end
end SPLP.Window.Fresh
