/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinReindex
import SPLP.WindowFreshLayer

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

abbrev BlockIndex (n : ℕ) := Bool × Fin (n + 1)

def blockWord {n : ℕ} (w : BlockIndex n → Bool) (t : Bool) : Fin (n + 1) → Bool := fun i => w (t, i)

/-- Swap the two lower words, leaving both top coins in place. -/
def swapLowerIndex (n : ℕ) : Equiv.Perm (BlockIndex n) where
  toFun p := if p.2 = Fin.last n then p else (!p.1, p.2)
  invFun p := if p.2 = Fin.last n then p else (!p.1, p.2)
  left_inv p := by
    obtain ⟨t, j⟩ := p
    by_cases hj : j = Fin.last n <;> simp [hj]
  right_inv p := by
    obtain ⟨t, j⟩ := p
    by_cases hj : j = Fin.last n <;> simp [hj]

@[simp] theorem swapLowerIndex_top (n : ℕ) (t : Bool) :
    swapLowerIndex n (t, Fin.last n) = (t, Fin.last n) := by simp [swapLowerIndex]

@[simp] theorem swapLowerIndex_lower {n : ℕ} (t : Bool) (i : Fin n) :
    swapLowerIndex n (t, i.castSucc) = (!t, i.castSucc) := by simp [swapLowerIndex]

def swapLower {n : ℕ} (w : BlockIndex n → Bool) : BlockIndex n → Bool := fun i => w (swapLowerIndex n i)

theorem swapLower_twice {n : ℕ} (w : BlockIndex n → Bool) : swapLower (swapLower w) = w := by
  funext p
  exact congrArg w ((swapLowerIndex n).left_inv p)

@[simp] theorem swapLower_top {n : ℕ} (w : BlockIndex n → Bool) (t : Bool) :
    blockWord (swapLower w) t (Fin.last n) = blockWord w t (Fin.last n) := by
  simp [blockWord, swapLower]

@[simp] theorem swapLower_lower {n : ℕ} (w : BlockIndex n → Bool) (t : Bool) (i : Fin n) :
    blockWord (swapLower w) t i.castSucc = blockWord w (!t) i.castSucc := by
  simp [blockWord, swapLower]

def TopSelected {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) : Prop :=
  Fin.last n ∈ fixedSupport F (blockWord w false)

theorem topSelected_swapLower {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    TopSelected F (swapLower w) ↔ TopSelected F w := by
  simp only [TopSelected, mem_fixedSupport, swapLower_top]

/-- Use the second word for the lower call even when the top does not
update. The discarded lower word is swapped into the unused position. -/
def reorderBlock {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) : BlockIndex n → Bool :=
  if TopSelected F w then w else swapLower w

theorem reorderBlock_twice {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    reorderBlock F (reorderBlock F w) = w := by
  by_cases ht : TopSelected F w
  · simp only [reorderBlock, if_pos ht]
  · have hn : ¬TopSelected F (swapLower w) := (topSelected_swapLower F w).not.mpr ht
    simp only [reorderBlock, if_neg ht, if_neg hn, swapLower_twice]

def reorderBlockEquiv {n : ℕ} (F : Rows (Fin (n + 1))) :
    (BlockIndex n → Bool) ≃ (BlockIndex n → Bool) where
  toFun := reorderBlock F
  invFun := reorderBlock F
  left_inv := reorderBlock_twice F
  right_inv := reorderBlock_twice F

theorem reorderBlock_weight {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    FiniteCoins.weight b (reorderBlock F w) = FiniteCoins.weight b w := by
  by_cases ht : TopSelected F w
  · simp only [reorderBlock, if_pos ht]
  · simp only [reorderBlock, if_neg ht]
    exact FiniteCoins.weight_reindex b (swapLowerIndex n) w

end
end SPLP.Window.Fresh
