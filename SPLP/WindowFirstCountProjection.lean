/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstCountingCoin
import SPLP.WindowBlockProjection

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem firstCountsAt_dropLast {n : ℕ} (r : Fin n) (ps : List (Fin (n + 1))) :
    firstCountsAt r.castSucc ps = firstCountsAt r (ps.filterMap (Fin.lastCases none some)) := by
  induction ps with
  | nil => rfl
  | cons ν ps ih =>
    refine Fin.lastCases ?_ (fun μ => ?_) ν
    · have hh : ¬Fin.last n ≤ r.castSucc := not_le_of_gt (Fin.castSucc_lt_last r)
      simp [firstCountsAt, hh, ih]
    · simp [firstCountsAt, ih]

/-- Deleting top pivots preserves every lower first-effective indicator.
The one remaining indicator is that of the top itself. -/
theorem firstCount_split {n : ℕ} (ps : List (Fin (n + 2))) :
    firstCount ps = firstCount (ps.filterMap (Fin.lastCases none some)) +
      (if firstCountsAt (Fin.last (n + 1)) ps = true then 1 else 0) := by
  calc
    _ = (∑ r : Fin (n + 1), if r.val ≠ 0 ∧ firstCountsAt r.castSucc ps = true then 1 else 0) +
        (if firstCountsAt (Fin.last (n + 1)) ps = true then 1 else 0) := by
      unfold firstCount
      rw [Fin.sum_univ_castSucc]
      simp
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [firstCountsAt_dropLast]

theorem firstCountsAt_top_runTape {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (rest : List (Fin (n + 1) → Bool)) :
    firstCountsAt (Fin.last n) (runTape F (τ :: rest)).pivots = decide (Fin.last n ∈ fixedSupport F τ) := by
  by_cases he : fixedSupport F τ = ∅
  · simp [runTape, he, firstCountsAt]
  · by_cases ht : Fin.last n ∈ fixedSupport F τ
    · have hp : pivot F τ he = Fin.last n :=
        le_antisymm (Fin.le_last _) (pivot_max F τ he _ ht)
      simp [runTape, he, firstCountsAt, hp, ht]
    · have hp : pivot F τ he ≠ Fin.last n := by
        intro hh
        apply ht
        rw [← hh]
        exact pivot_mem F τ he
      simp [runTape, he, firstCountsAt, Fin.le_last, hp, ht]

theorem blockTape_top_record {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (rest : List (Fin (n + 1) → Bool)) :
    firstCountsAt (Fin.last n) (runTape F (blockTape F w ++ rest)).pivots = decide (TopSelected F w) := by
  unfold blockTape
  split_ifs with ht
  · have hm : Fin.last n ∈ fixedSupport F (blockWord w false) := ht
    simpa [TopSelected, hm] using firstCountsAt_top_runTape F (blockWord w false) (blockWord w true :: rest)
  · have hm : Fin.last n ∉ fixedSupport F (blockWord w false) := ht
    simpa [TopSelected, hm] using firstCountsAt_top_runTape F (blockWord w false) rest

theorem firstCountsAt_top_lowerFirstBlocks {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool)) :
    firstCountsAt (Fin.last n) (runBlocks lowerFirstBlock F (w :: ws)).pivots = decide (TopSelected F w) := by
  rw [lowerFirstBlocks_execution]
  simp only [flattenBlocks]
  rw [blockTape_top_record]
  by_cases ht : TopSelected F w <;> simp [reorderBlock, ht, topSelected_swapLower]

end
end SPLP.Window.Fresh
