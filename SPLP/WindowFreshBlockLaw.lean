/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCoinBlockSwap

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Full state just before a retained lower call, its actual support,
and whether a preceding top replacement was performed. This determines
growth/replacement, the next full row state and the number of calls. -/
structure BlockView (n : ℕ) where
  beforeLower : Rows (Fin (n + 1))
  support : Finset (Fin (n + 1))
  topUpdated : Bool

/-- Consume the first word; consume the second only after a top update. -/
def serialBlock {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) : BlockView n :=
  if ht : TopSelected F w then
    let G := topRefreshChoice F (blockWord w false)
    ⟨G, fixedSupport G (blockWord w true), true⟩
  else ⟨F, fixedSupport F (blockWord w false), false⟩

/-- The lower call always uses its independent second lower word. The
first word supplies the top decision and any refreshed top row. -/
def lowerFirstBlock {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) : BlockView n :=
  ⟨topRefreshChoice F (blockWord w false),
    (fixedSupport F.dropLast (fun i => blockWord w true i.castSucc)).image Fin.castSucc,
    decide (TopSelected F w)⟩

theorem support_of_top_absent {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∉ fixedSupport F τ) :
    fixedSupport F τ = (fixedSupport F.dropLast (fun i => τ i.castSucc)).image Fin.castSucc := by
  rw [← dropSupport_fixed]
  exact (dropSupport_image _ ht).symm

theorem support_after_top_refresh {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ υ : Fin (n + 1) → Bool) (ht : Fin.last n ∈ fixedSupport F τ) :
    fixedSupport (topRefreshChoice F τ) υ =
      (fixedSupport F.dropLast (fun i => υ i.castSucc)).image Fin.castSucc := by
  have hp : 0 < (topRefreshChoice F τ).gamma (Fin.last n) := by
    simpa only [topRefreshChoice, dif_pos ht] using
      admissible_replace_positive F _ (Fin.last n) ht (fun j _ => Fin.le_last j) (fixedSupport_admissible F τ)
  have hn : Fin.last n ∉ fixedSupport (topRefreshChoice F τ) υ := by
    intro hh
    exact (not_le_of_gt hp) ((fixedSupport_admissible _ υ).1 _ hh)
  rw [support_of_top_absent _ υ hn, refreshChoice_dropLast]

/-- Pointwise identification after an explicit invertible rearrangement
of the sampled words, retaining the full state and support. -/
theorem serialBlock_reorder {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    serialBlock F (reorderBlock F w) = lowerFirstBlock F w := by
  by_cases ht : TopSelected F w
  · have hs := support_after_top_refresh F (blockWord w false) (blockWord w true) ht
    simp [reorderBlock, serialBlock, lowerFirstBlock, ht, hs]
  · have hn : ¬TopSelected F (swapLower w) := (topSelected_swapLower F w).not.mpr ht
    have hrow : topRefreshChoice F (blockWord w false) = F := by
      unfold topRefreshChoice
      exact dif_neg ht
    have hs := support_of_top_absent F (blockWord (swapLower w) false) hn
    simp only [swapLower_lower, Bool.not_false] at hs
    simp [reorderBlock, serialBlock, lowerFirstBlock, ht, hn, hrow, hs]

/-- Equality of the complete local laws, for every real observable. -/
theorem fresh_block_expectation {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (f : BlockView n → ℝ) :
    FiniteCoins.expectation b (fun w => f (lowerFirstBlock F w)) =
      FiniteCoins.expectation b (fun w => f (serialBlock F w)) := by
  have hh := FiniteCoins.expectation_equiv b (reorderBlockEquiv F) (reorderBlock_weight b F)
    (fun w => f (serialBlock F w))
  change FiniteCoins.expectation b (fun w => f (serialBlock F (reorderBlock F w))) = _ at hh
  simpa only [serialBlock_reorder] using hh

theorem fresh_block_mass {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (P : BlockView n → Prop) :
    FiniteCoins.mass b (fun w => P (lowerFirstBlock F w)) =
      FiniteCoins.mass b (fun w => P (serialBlock F w)) := by
  have hh := FiniteCoins.mass_equiv b (reorderBlockEquiv F) (reorderBlock_weight b F)
    (fun w => P (serialBlock F w))
  change FiniteCoins.mass b (fun w => P (serialBlock F (reorderBlock F w))) = _ at hh
  simpa only [serialBlock_reorder] using hh

end
end SPLP.Window.Fresh
