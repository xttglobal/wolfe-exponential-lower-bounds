/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLowerStoppingTime

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def lowerOnlyBlock {n : ℕ} (τ : Fin n → Bool) : BlockIndex n → Bool :=
  fun p => if p.1 then lowerCallWord false τ p.2 else false

@[simp] theorem lowerWord_lowerOnlyBlock {n : ℕ} (τ : Fin n → Bool) :
    lowerWord (lowerOnlyBlock τ) = τ := by
  funext i
  simp [lowerWord, lowerOnlyBlock, blockWord]

theorem top_absent_positive {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (hp : 0 < F.gamma (Fin.last n)) :
    Fin.last n ∉ fixedSupport F τ := by
  intro hm
  exact (not_le_of_gt hp) ((fixedSupport_admissible F τ).1 _ hm)

theorem topRefreshChoice_positive {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (hp : 0 < F.gamma (Fin.last n)) : topRefreshChoice F τ = F := by
  rw [topRefreshChoice, dif_neg (top_absent_positive F τ hp)]

theorem lowerFirstBlock_positive {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (hp : 0 < F.gamma (Fin.last n)) :
    lowerFirstBlock F w = ⟨F, (fixedSupport F.dropLast (lowerWord w)).image Fin.castSucc, false⟩ := by
  have hn : ¬TopSelected F w := top_absent_positive F (blockWord w false) hp
  simp only [lowerFirstBlock, topRefreshChoice_positive F _ hp, hn, decide_false]
  rfl

/-- A transition driven only by a lower word. It is used by the eligibility
search only when the top gamma is positive and the lower support is nonempty. -/
def quietAdvance {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin n → Bool) : Rows (Fin (n + 1)) :=
  (blockOutcome (lowerFirstBlock F (lowerOnlyBlock τ))).terminal

theorem block_terminal_positive {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (hp : 0 < F.gamma (Fin.last n)) :
    (blockOutcome (lowerFirstBlock F w)).terminal = quietAdvance F (lowerWord w) := by
  unfold quietAdvance
  rw [lowerFirstBlock_positive F w hp, lowerFirstBlock_positive F _ hp, lowerWord_lowerOnlyBlock]

theorem quietAdvance_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin n → Bool)
    (he : fixedSupport F.dropLast τ ≠ ∅) :
    (quietAdvance F τ).dropLast = advance F.dropLast τ he := by
  have hh := congrArg Result.terminal (lowerFirstBlock_dropLast F (lowerOnlyBlock τ))
  change (quietAdvance F τ).dropLast = (runTape F.dropLast [lowerWord (lowerOnlyBlock τ)]).terminal at hh
  simpa only [lowerWord_lowerOnlyBlock, runTape, dif_neg he] using hh

theorem quietAdvance_top_row {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin n → Bool)
    (hp : 0 < F.gamma (Fin.last n)) (he : fixedSupport F.dropLast τ ≠ ∅) :
    (quietAdvance F τ).row (Fin.last n) = F.row (Fin.last n) := by
  have hl : fixedSupport F.dropLast (lowerWord (lowerOnlyBlock τ)) ≠ ∅ := by
    simpa only [lowerWord_lowerOnlyBlock] using he
  have hu := (retained_empty_lower F (lowerOnlyBlock τ)).not.mpr hl
  rw [quietAdvance, retained_advance_terminal F _ hu, retained_advance_top_row,
    topRefreshChoice_positive F _ hp]

theorem quietAdvance_above {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1))) (τ : Fin n → Bool)
    (he : fixedSupport F.dropLast τ ≠ ∅) (hr : r < pivot F.dropLast τ he) :
    AbovePath r.castSucc F (quietAdvance F τ) := by
  have hl : fixedSupport F.dropLast (lowerWord (lowerOnlyBlock τ)) ≠ ∅ := by
    simpa only [lowerWord_lowerOnlyBlock] using he
  rw [quietAdvance, blockAdvance_terminal F _ hl]
  apply blockAdvance_above r F _ hl
  simpa only [lowerWord_lowerOnlyBlock] using hr

end
end SPLP.Window.Fresh
