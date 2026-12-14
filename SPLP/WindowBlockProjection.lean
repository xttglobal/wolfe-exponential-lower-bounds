/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockTape

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem retained_call_pivot {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool)
    (hl : fixedSupport F.dropLast lower ≠ ∅)
    (hu : fixedSupport (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) ≠ ∅) :
    pivot (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) hu =
      (pivot F.dropLast lower hl).castSucc := by
  apply le_antisymm
  · have hm := pivot_mem (topRefreshChoice F τ) (lowerCallWord (τ (Fin.last n)) lower) hu
    rw [retained_call_support] at hm
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
    rw [← he]
    exact pivot_max F.dropLast lower hl i hi
  · apply pivot_max
    rw [retained_call_support]
    exact Finset.mem_image.mpr ⟨_, pivot_mem F.dropLast lower hl, rfl⟩

theorem retained_call_result {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (lower : Fin n → Bool) :
    (runTape (topRefreshChoice F τ) [lowerCallWord (τ (Fin.last n)) lower]).dropLast =
      runTape F.dropLast [lower] := by
  by_cases hl : fixedSupport F.dropLast lower = ∅
  · have hu := (retained_call_empty_iff F τ lower).mpr hl
    simp [runTape, hl, hu, Result.dropLast, refreshChoice_dropLast]
  · have hu := (retained_call_empty_iff F τ lower).not.mpr hl
    have hp := retained_call_pivot F τ lower hl hu
    have ha := retained_call_advance F τ lower hl hu
    simp [runTape, hl, hu, Result.dropLast, hp, ha]

theorem lowerFirstBlock_lowerOutcome {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    lowerOutcome (lowerFirstBlock F w) =
      runTape (topRefreshChoice F (blockWord w false))
        [lowerCallWord (blockWord w false (Fin.last n)) (fun i => blockWord w true i.castSucc)] := by
  unfold lowerFirstBlock
  rw [← retained_call_support]
  exact lowerOutcome_word _ _ _

theorem lowerFirstBlock_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    (blockOutcome (lowerFirstBlock F w)).dropLast =
      runTape F.dropLast [fun i => blockWord w true i.castSucc] := by
  unfold blockOutcome
  split_ifs <;>
    simp only [dropLast_prependTop, lowerFirstBlock_lowerOutcome, retained_call_result]

/-- Every finite lower-first execution projects to the literal lower
tape, with top pivots deleted and the completion flag preserved. -/
theorem lowerFirstBlocks_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    (runBlocks lowerFirstBlock F ws).dropLast =
      runTape F.dropLast (ws.map (fun w i => blockWord w true i.castSucc)) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    have hrow := congrArg Result.terminal (lowerFirstBlock_dropLast F w)
    change (blockOutcome (lowerFirstBlock F w)).terminal.dropLast = _ at hrow
    simp only [runBlocks, Result.dropLast_join, List.map_cons]
    rw [ih, hrow, lowerFirstBlock_dropLast]
    exact (runTape_append F.dropLast [fun i => blockWord w true i.castSucc]
      (ws.map (fun w i => blockWord w true i.castSucc))).symm

/-- The projection identity also holds at every prefix, before or after
growth. Thus no intermediate lower execution is lost in the endpoint law. -/
theorem lowerFirstBlocks_prefix_dropLast {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (k : ℕ) :
    (runBlocks lowerFirstBlock F (ws.take k)).dropLast =
      runTape F.dropLast ((ws.map (fun w i => blockWord w true i.castSucc)).take k) := by
  simpa only [List.map_take] using lowerFirstBlocks_dropLast F (ws.take k)

/-- One block per lower call suffices. This improves the uniform upper
cap by a factor of two whenever the lower process is nonempty. -/
theorem lowerFirstBlocks_finished_lower_cap {n : ℕ} (F : Rows (Fin (n + 2)))
    (ws : List (BlockIndex (n + 1) → Bool)) (hcap : 2 ^ n ≤ ws.length) :
    (runBlocks lowerFirstBlock F ws).finished = true := by
  have hh := congrArg Result.finished (lowerFirstBlocks_dropLast F ws)
  change (runBlocks lowerFirstBlock F ws).finished = _ at hh
  rw [hh]
  exact runTape_finishes _ _ (by simpa only [List.length_map] using hcap)

end
end SPLP.Window.Fresh
