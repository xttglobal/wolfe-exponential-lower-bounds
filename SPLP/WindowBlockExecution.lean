/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshBlockLaw
import SPLP.WindowCoinTape

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def prependTop {n : ℕ} (out : Result (n + 1)) : Result (n + 1) :=
  ⟨out.terminal, Fin.last n :: out.pivots, out.finished⟩

def lowerOutcome {n : ℕ} (v : BlockView n) : Result (n + 1) :=
  if he : v.support = ∅ then ⟨v.beforeLower, [], true⟩
  else
    let ν := v.support.max' (Finset.nonempty_iff_ne_empty.mpr he)
    ⟨v.beforeLower.replace v.support ν (Finset.max'_mem _ _) (fun j hj => Finset.le_max' _ j hj), [ν], false⟩

def blockOutcome {n : ℕ} (v : BlockView n) : Result (n + 1) :=
  if v.topUpdated then prependTop (lowerOutcome v) else lowerOutcome v

def blockTape {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) : List (Fin (n + 1) → Bool) :=
  if TopSelected F w then [blockWord w false, blockWord w true] else [blockWord w false]

theorem lowerOutcome_word {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool) (t : Bool) :
    lowerOutcome (BlockView.mk F (fixedSupport F τ) t) = runTape F [τ] := by
  by_cases he : fixedSupport F τ = ∅ <;> simp [lowerOutcome, runTape, he, advance, pivot]

theorem runTape_cons_top {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (rest : List (Fin (n + 1) → Bool)) (ht : Fin.last n ∈ fixedSupport F τ) :
    runTape F (τ :: rest) = prependTop (runTape (topRefreshChoice F τ) rest) := by
  have he : fixedSupport F τ ≠ ∅ := Finset.ne_empty_of_mem ht
  have hp : pivot F τ he = Fin.last n :=
    le_antisymm (Fin.le_last _) (pivot_max F τ he _ ht)
  have ha := advance_eq_replace F τ he (Fin.last n) ht (fun j _ => Fin.le_last j)
  have hg : topRefreshChoice F τ = F.replace (fixedSupport F τ) (Fin.last n) ht
      (fun j _ => Fin.le_last j) := by simp only [topRefreshChoice, dif_pos ht]
  simp only [runTape, dif_neg he, hp, ha, hg, prependTop]

/-- A serial block is exactly the literal tape interpreter on one or
two calls. Terminal rows, all pivots and the stop flag agree. -/
theorem serialBlock_execution {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    runTape F (blockTape F w) = blockOutcome (serialBlock F w) := by
  by_cases ht : TopSelected F w
  · have hh := runTape_cons_top F (blockWord w false) [blockWord w true] ht
    simpa [blockTape, serialBlock, ht, blockOutcome, lowerOutcome_word] using hh
  · simp [blockTape, serialBlock, ht, blockOutcome, lowerOutcome_word]

theorem fresh_block_outcome_mass {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (P : Result (n + 1) → Prop) :
    FiniteCoins.mass b (fun w => P (blockOutcome (lowerFirstBlock F w))) =
      FiniteCoins.mass b (fun w => P (runTape F (blockTape F w))) := by
  have hh := fresh_block_mass b F (fun v => P (blockOutcome v))
  simpa only [serialBlock_execution] using hh

end
end SPLP.Window.Fresh
