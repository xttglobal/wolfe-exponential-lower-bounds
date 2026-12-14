/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockPrefixResume

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The actual post-count state has the marked gamma and preserved prefix
needed by the eligible-call theorem. Its remaining lower tape is complete. -/
theorem trialEntry_counted_spec {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (w : BlockCoinIndex depth n → Bool)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true)
    (hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true) :
    (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).finished = false ∧
      1 ≤ (trialEntry F r w).gamma r.castSucc ∧
      (∀ j < r, 0 ≤ (trialEntry F r w).gamma j.castSucc) ∧
      (trialEntry F r w).row (Fin.last n) = (deferredScan r F (blockWords w)).state.row (Fin.last n) ∧
      (runTape (trialEntry F r w).dropLast ((lowerDrivingTape w).drop (trialCut F r w))).finished = true := by
  have hmap : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
  have hf' : (runTape F.dropLast ((blockWords w).map lowerWord)).finished = true := by rwa [hmap]
  obtain ⟨H, v, rest, pre, hv⟩ := firstLowerVisit_exists r F (blockWords w) hf'
  have hc' : lowerWord v r = true := (hv.counted_iff hF hr).mp (by rwa [hmap])
  obtain ⟨hl, _, hlarge, hbelow⟩ := hv.counting_step hF hr hc'
  have hcut : trialCut F r w = pre.length + 1 := by rw [trialCut_eq_length]; exact hv.scan.2
  have htake : (blockWords w).take (trialCut F r w) = pre ++ [v] := by
    rw [hcut, hv.decomposition, List.take_length_add_append]
    rfl
  have hdrop : (lowerDrivingTape w).drop (trialCut F r w) = rest.map lowerWord := by
    rw [← hmap, hv.decomposition, List.map_append, List.map_cons, hcut]
    simpa only [List.length_map, List.drop_succ_cons, List.drop_zero] using
      (List.drop_length_add_append (l₁ := pre.map lowerWord) (l₂ := lowerWord v :: rest.map lowerWord) 1)
  have hentry : trialEntry F r w = blockAdvance H v hl := by
    unfold trialEntry
    rw [htake]
    exact (hv.postfix hl).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htake]
    exact (hv.postfix hl).2
  · rwa [hentry]
  · intro j hj
    rw [hentry, hbelow j.castSucc (show j.castSucc < r.castSucc from hj)]
    split_ifs <;> norm_num
  · rw [hentry, hv.scan.1]
    exact retained_advance_top_row H v _
  · rw [hentry, hdrop]
    exact hv.suffix_finished hl hf'

theorem trialSearch_found_of_counted {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (w : BlockCoinIndex depth n → Bool)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true)
    (hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true)
    (hm : r.castSucc ∈ (deferredScan r F (blockWords w)).state.row (Fin.last n)) :
    trialSearch F r w ≠ none := by
  obtain ⟨_, hlarge, hbelow, hrow, hfinish⟩ := trialEntry_counted_spec F r hF hr w hc hf
  have hm' : r.castSucc ∈ (trialEntry F r w).row (Fin.last n) := by rwa [hrow]
  obtain ⟨k, H, hs⟩ := eligibleLower_exists_marked (trialEntry F r w) r _ hm' hlarge hbelow hfinish
  change eligibleLower _ _ ≠ none
  rw [hs]
  exact Option.some_ne_none _

end
end SPLP.Window.Fresh
