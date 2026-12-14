/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowDistinctTrialIntervals

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Literal block positions of top updates. The recursion stops at
growth, just as the execution does. -/
def topUpdateIndices {n : ℕ} : Rows (Fin (n + 1)) → List (BlockIndex n → Bool) → Finset ℕ
  | _, [] => ∅
  | F, w :: ws =>
      let out := blockOutcome (lowerFirstBlock F w)
      let tail := if out.finished then ∅ else (topUpdateIndices out.terminal ws).image Nat.succ
      if TopSelected F w then insert 0 tail else tail

theorem mem_topUpdateIndices {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (i : ℕ) :
    i ∈ topUpdateIndices F ws ↔
      (runBlocks lowerFirstBlock F (ws.take i)).finished = false ∧
        ∃ u, ws[i]? = some u ∧ TopSelected (runBlocks lowerFirstBlock F (ws.take i)).terminal u := by
  induction ws generalizing F i with
  | nil => simp [topUpdateIndices, runBlocks]
  | cons w ws ih =>
    cases i with
    | zero =>
      by_cases ht : TopSelected F w <;>
        cases hf : (blockOutcome (lowerFirstBlock F w)).finished <;>
          simp [topUpdateIndices, ht, hf, Finset.mem_image, runBlocks]
    | succ i =>
      by_cases ht : TopSelected F w <;>
        cases hf : (blockOutcome (lowerFirstBlock F w)).finished <;>
          simp [topUpdateIndices, ht, hf, Finset.mem_image, ih,
            List.take_succ_cons, runBlocks, Result.join]

theorem lowerOutcome_top_count {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    (lowerOutcome (lowerFirstBlock F w)).pivots.count (Fin.last n) = 0 := by
  rw [lowerFirstBlock_lowerOutcome]
  change (runTape (topRefreshChoice F (blockWord w false)) [retainedWord w]).pivots.count (Fin.last n) = 0
  by_cases hl : fixedSupport F.dropLast (lowerWord w) = ∅
  · have hu := (retained_empty_lower F w).mpr hl
    simp [runTape, hu]
  · have hu := (retained_empty_lower F w).not.mpr hl
    have hp := retained_pivot_lower F w hl hu
    simp [runTape, hu, hp]

theorem blockOutcome_top_count {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    (blockOutcome (lowerFirstBlock F w)).pivots.count (Fin.last n) = if TopSelected F w then 1 else 0 := by
  have hc := lowerOutcome_top_count F w
  unfold blockOutcome
  have ht : (lowerFirstBlock F w).topUpdated = decide (TopSelected F w) := rfl
  rw [ht]
  by_cases he : TopSelected F w <;> simp [he, prependTop, hc]

/-- Cardinality of the literal update positions equals the top-pivot
count in the full returned execution record. -/
theorem topUpdateIndices_card {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) :
    (topUpdateIndices F ws).card = (runBlocks lowerFirstBlock F ws).pivots.count (Fin.last n) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    have hz : 0 ∉ (topUpdateIndices (blockOutcome (lowerFirstBlock F w)).terminal ws).image Nat.succ := by
      simp [Finset.mem_image]
    have himage : ((topUpdateIndices (blockOutcome (lowerFirstBlock F w)).terminal ws).image Nat.succ).card =
        (topUpdateIndices (blockOutcome (lowerFirstBlock F w)).terminal ws).card :=
      Finset.card_image_of_injective _ Nat.succ_injective
    by_cases ht : TopSelected F w <;>
      cases hf : (blockOutcome (lowerFirstBlock F w)).finished <;>
        simp [topUpdateIndices, ht, hf, runBlocks, Result.join, List.count_append,
          blockOutcome_top_count, hz, himage, ih, Nat.add_comm]

/-- The finite set used for injective charging embeds into the literal
top-pivot positions with the initial block erased. -/
theorem laterTopUpdateTimes_card_le {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) :
    (laterTopUpdateTimes F w).card ≤ ((topUpdateIndices F (blockWords w)).erase 0).card := by
  apply Finset.card_le_card_of_injOn (fun t : Fin (depth + 1) => t.val)
  · intro t ht
    obtain ⟨hz, hu, hs⟩ := (Finset.mem_filter.mp ht).2
    apply Finset.mem_erase.mpr
    refine ⟨hz, (mem_topUpdateIndices F (blockWords w) t.val).mpr ⟨hu, ?_⟩⟩
    have hi : t.val < (blockWords w).length := by
      simpa only [blockWords, List.length_ofFn] using t.isLt
    refine ⟨(blockWords w)[t.val], List.getElem?_eq_getElem hi, ?_⟩
    simpa only [blockWords, List.getElem_ofFn] using hs
  · intro a _ b _ hab
    exact Fin.ext hab

theorem topUpdateIndices_initial {depth n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : BlockCoinIndex depth (n + 1) → Bool) :
    0 ∈ topUpdateIndices F (blockWords w) ↔ w (initialTopIndex depth (n + 1)) = true := by
  rw [mem_topUpdateIndices]
  simp [blockWords, List.ofFn_succ, runBlocks, topSelected_natural F hF, initialTopIndex]

/-- The concrete successful-trial count is bounded by G-B for the
literal pivot record, with B the actual initial top coin. -/
theorem successfulIntervalTrials_le_top_count_sub_initial {depth n : ℕ}
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : BlockCoinIndex depth (n + 1) → Bool) :
    (successfulIntervalTrials F w).card ≤
      (runBlocks lowerFirstBlock F (blockWords w)).pivots.count (Fin.last (n + 1)) -
        (if w (initialTopIndex depth (n + 1)) = true then 1 else 0) := by
  have hh := (successfulIntervalTrials_card_le F w).trans (laterTopUpdateTimes_card_le F w)
  by_cases hb : w (initialTopIndex depth (n + 1)) = true
  · have hm := (topUpdateIndices_initial F hF w).mpr hb
    simpa only [Finset.card_erase_of_mem hm, topUpdateIndices_card, if_pos hb] using hh
  · have hm := (topUpdateIndices_initial F hF w).not.mpr hb
    simpa only [Finset.erase_eq_of_notMem hm, topUpdateIndices_card, if_neg hb, Nat.sub_zero] using hh

end
end SPLP.Window.Fresh
