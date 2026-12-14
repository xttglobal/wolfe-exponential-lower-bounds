/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRefreshExposure
import SPLP.WindowCoinExecution

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Keep the already sampled top decision, and use the independently
supplied word for the retained lower call. -/
def lowerCallWord {n : ℕ} (top : Bool) (lower : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases top lower

@[simp] theorem lowerCallWord_top {n : ℕ} (top : Bool) (lower : Fin n → Bool) :
    lowerCallWord top lower (Fin.last n) = top := by simp [lowerCallWord]

@[simp] theorem lowerCallWord_lower {n : ℕ} (top : Bool) (lower : Fin n → Bool) (i : Fin n) :
    lowerCallWord top lower i.castSucc = lower i := by simp [lowerCallWord]

theorem refreshChoice_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool) :
    (topRefreshChoice F τ).dropLast = F.dropLast := by
  unfold topRefreshChoice
  split_ifs with ht
  · exact dropLast_replace_top F _ ht _
  · rfl

/-- If the top was refreshed it is strictly positive. Otherwise retain
the same top coin, so the next retained call still excludes it. -/
theorem retained_call_excludes_top {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool) :
    Fin.last n ∉ fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) := by
  by_cases ht : Fin.last n ∈ fixedSupport F τ
  · have hp := admissible_replace_positive F _ (Fin.last n) ht
      (fun j _ => Fin.le_last j) (fixedSupport_admissible F τ)
    intro hh
    have hn := (fixedSupport_admissible (topRefreshChoice F τ)
      (lowerCallWord (τ (Fin.last n)) lower)).1 (Fin.last n) hh
    simp only [topRefreshChoice, dif_pos ht] at hn
    linarith
  · have he : topRefreshChoice F τ = F := by simp only [topRefreshChoice, dif_neg ht]
    rw [he]
    simpa only [mem_fixedSupport, lowerCallWord_top] using ht

/-- Exact retained support: all lower choices come from the independent
lower word, regardless of whether the preceding top refresh occurred. -/
theorem retained_call_support {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool) :
    fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) =
      (fixedSupport F.dropLast lower).image Fin.castSucc := by
  have hd := dropSupport_fixed (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower)
  simp only [refreshChoice_dropLast, lowerCallWord_lower] at hd
  rw [← hd]
  exact (dropSupport_image _ (retained_call_excludes_top F τ lower)).symm

theorem retained_call_empty_iff {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool) :
    fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) = ∅ ↔
      fixedSupport F.dropLast lower = ∅ := by
  rw [retained_call_support, Finset.image_eq_empty]

/-- The actual retained replacement projects to exactly the lower
replacement selected by the independent lower word. -/
theorem retained_call_advance {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool) (hl : fixedSupport F.dropLast lower ≠ ∅)
    (hu : fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) ≠ ∅) :
    (advance (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) hu).dropLast =
      advance F.dropLast lower hl := by
  let ν := pivot F.dropLast lower hl
  have hν : ν.castSucc ∈ fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) := by
    rw [retained_call_support]
    exact Finset.mem_image.mpr ⟨ν, pivot_mem F.dropLast lower hl, rfl⟩
  have hm : ∀ j ∈ fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower), j ≤ ν.castSucc := by
    intro j hj
    rw [retained_call_support] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact pivot_max F.dropLast lower hl i hi
  rw [advance_eq_replace _ _ hu ν.castSucc hν hm, dropLast_replace_lower]
  have hd := dropSupport_fixed (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower)
  simp only [refreshChoice_dropLast, lowerCallWord_lower] at hd
  apply Rows.ext_rows
  intro j
  simp [advance, Rows.replace, ν, hd, refreshChoice_dropLast]

end
end SPLP.Window.Fresh
