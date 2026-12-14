/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstCountSample
import SPLP.WindowHiddenTopBit

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem TopBitEquivalent.dropLast_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) : F.dropLast = G.dropLast := by
  apply Rows.ext_rows
  intro j
  change dropSupport (F.row j.castSucc) = dropSupport (G.row j.castSucc)
  rw [h.lower j]

theorem topRefreshChoice_zero {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (τ : Fin (n + 1) → Bool) :
    (topRefreshChoice F τ).gamma r.castSucc = 0 := by
  unfold topRefreshChoice
  split_ifs with ht
  · rw [gamma_replace_below F _ _ ht _ r.castSucc (Fin.castSucc_lt_last r), hz]
  · exact hz

theorem TopBitEquivalent.top_selected {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0)
    (τ υ : Fin (n + 1) → Bool) (hword : ∀ j, j ≠ r.castSucc → τ j = υ j) :
    Fin.last n ∈ fixedSupport F τ ↔ Fin.last n ∈ fixedSupport G υ := by
  simp only [mem_fixedSupport, h.gamma_eq hz,
    hword (Fin.last n) (Fin.castSucc_ne_last r).symm]

/-- Both the old hidden row bit and the newly drawn marked bit may
differ. The top decision and all remaining row information agree. -/
theorem TopBitEquivalent.refreshChoice {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0)
    (τ υ : Fin (n + 1) → Bool) (hword : ∀ j, j ≠ r.castSucc → τ j = υ j) :
    TopBitEquivalent (topRefreshChoice F τ) (topRefreshChoice G υ) r := by
  by_cases ht : Fin.last n ∈ fixedSupport F τ
  · have hu := (h.top_selected hz τ υ hword).mp ht
    simp only [topRefreshChoice, dif_pos ht, dif_pos hu]
    constructor
    · intro j
      simp [Rows.replace, h.lower j]
    · simp only [Rows.replace, ite_true]
      ext j
      by_cases hj : j = r.castSucc
      · simp [hj]
      · simp only [Finset.mem_erase, mem_fixedSupport, h.gamma_eq hz, hword j hj]
  · have hu := (h.top_selected hz τ υ hword).not.mp ht
    simpa only [topRefreshChoice, dif_neg ht, dif_neg hu] using h

namespace Fresh

theorem hidden_pivot_eq {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : SPLP.Window.TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0)
    (τ : Fin (n + 1) → Bool) (hf : fixedSupport F τ ≠ ∅) (hg : fixedSupport G τ ≠ ∅) :
    pivot F τ hf = pivot G τ hg := by
  have hs := h.support_eq hz τ
  apply le_antisymm
  · apply pivot_max G τ hg
    rw [← hs]
    exact pivot_mem F τ hf
  · apply pivot_max F τ hf
    rw [hs]
    exact pivot_mem G τ hg

theorem hidden_advance {n : ℕ} {F G : Rows (Fin (n + 1))} {r : Fin n}
    (h : SPLP.Window.TopBitEquivalent F G r) (hz : F.gamma r.castSucc = 0)
    (τ : Fin (n + 1) → Bool) (hf : fixedSupport F τ ≠ ∅) (hg : fixedSupport G τ ≠ ∅) :
    SPLP.Window.TopBitEquivalent (advance F τ hf) (advance G τ hg) r := by
  have hs := h.support_eq hz τ
  have hp := hidden_pivot_eq h hz τ hf hg
  constructor
  · intro j
    by_cases hj : j.castSucc = pivot G τ hg <;>
      simp [advance, Rows.replace, hs, hp, hj, h.lower j]
  · by_cases hj : Fin.last n = pivot G τ hg <;>
      simp [advance, Rows.replace, hs, hp, hj, h.top]

theorem advance_zero_above {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (τ : Fin (n + 1) → Bool)
    (he : fixedSupport F τ ≠ ∅) (hr : r.castSucc < pivot F τ he) :
    (advance F τ he).gamma r.castSucc = 0 := by
  rw [advance, gamma_replace_below F _ _ _ _ r.castSucc hr, hz]

end Fresh
end
end SPLP.Window
