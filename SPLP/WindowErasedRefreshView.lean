/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowHiddenRefreshStep

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Two candidate pairs may differ only at the fresh marked row bit. -/
def HiddenWordEq {n : ℕ} (r : Fin n) (w v : BlockIndex n → Bool) : Prop :=
  ∀ p, p ≠ (false, r.castSucc) → w p = v p

theorem HiddenWordEq.first {n : ℕ} {r : Fin n} {w v : BlockIndex n → Bool}
    (h : HiddenWordEq r w v) (j : Fin (n + 1)) (hj : j ≠ r.castSucc) :
    blockWord w false j = blockWord v false j := by
  apply h (false, j)
  intro he
  exact hj (congrArg Prod.snd he)

def retainedWord {n : ℕ} (w : BlockIndex n → Bool) : Fin (n + 1) → Bool :=
  lowerCallWord (blockWord w false (Fin.last n)) (fun i => blockWord w true i.castSucc)

theorem HiddenWordEq.retained {n : ℕ} {r : Fin n} {w v : BlockIndex n → Bool}
    (h : HiddenWordEq r w v) : retainedWord w = retainedWord v := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [retainedWord, lowerCallWord_top]
    exact h.first _ (Fin.castSucc_ne_last r).symm
  · simp only [retainedWord, lowerCallWord_lower]
    apply h (true, i.castSucc)
    intro he
    have hh := congrArg Prod.fst he
    cases hh

structure ErasedRowsView (n : ℕ) where
  lower : Rows (Fin n)
  erasedTop : Finset (Fin (n + 1))
  gamma : Fin (n + 1) → ℝ

def erasedView {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1))) : ErasedRowsView n :=
  ⟨F.dropLast, (F.row (Fin.last n)).erase r.castSucc, F.gamma⟩

theorem erasedView_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0) : erasedView r F = erasedView r G := by
  simp only [erasedView, h.dropLast_eq, h.top, h.gamma_eq hz]

/-- Reveal before/after gammas and erased rows, together with the actual
top decision. The fresh marked bit itself is deliberately absent. -/
abbrev RevealedRefresh (n : ℕ) := ErasedRowsView n × ErasedRowsView n × Bool

def observeRefresh {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) : RevealedRefresh n :=
  ⟨erasedView r F, erasedView r (topRefreshChoice F (blockWord w false)), decide (TopSelected F w)⟩

theorem observeRefresh_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0)
    {w v : BlockIndex n → Bool} (hw : HiddenWordEq r w v) :
    observeRefresh r F w = observeRefresh r G v := by
  have hr := h.refreshChoice hz (blockWord w false) (blockWord v false) hw.first
  have hg := erasedView_eq hr (topRefreshChoice_zero F r hz (blockWord w false))
  have ht : TopSelected F w ↔ TopSelected G v := h.top_selected hz _ _ hw.first
  have hb : decide (TopSelected F w) = decide (TopSelected G v) := by
    by_cases hf : TopSelected F w
    · have hh := ht.mp hf
      simp [hf, hh]
    · have hh := ht.not.mp hf
      simp [hf, hh]
  simp only [observeRefresh, erasedView_eq h hz, hg, hb]

/-- The retained call in the scan is exactly the lower call already
certified in the block interpreter. -/
theorem retained_advance_terminal {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool)
    (he : fixedSupport (topRefreshChoice F (blockWord w false)) (retainedWord w) ≠ ∅) :
    (blockOutcome (lowerFirstBlock F w)).terminal =
      advance (topRefreshChoice F (blockWord w false)) (retainedWord w) he := by
  dsimp only [retainedWord] at he ⊢
  unfold blockOutcome
  split_ifs <;>
    simp only [prependTop, lowerFirstBlock_lowerOutcome, runTape, dif_neg he]

end
end SPLP.Window.Fresh
