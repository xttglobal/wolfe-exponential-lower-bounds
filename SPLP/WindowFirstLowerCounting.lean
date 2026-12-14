/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstLowerPrefix

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- A counted lower first-effective coin is the actual retained pivot at r.
The pivot raises its gamma to at least one and preserves the natural prefix. -/
theorem FirstLowerVisit.counting_step {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (hc : lowerWord w r = true) :
    ∃ hl : fixedSupport H.dropLast (lowerWord w) ≠ ∅,
      PivotStep (topRefreshChoice H (blockWord w false)) (blockAdvance H w hl) r.castSucc ∧
      1 ≤ (blockAdvance H w hl).gamma r.castSucc ∧
      ∀ j < r.castSucc, (blockAdvance H w hl).gamma j = if j.val = 0 then 1 else 0 := by
  have hz := h.refreshed_above.first_effective_zero hF hr
  have hcoin : retainedWord w r.castSucc = true := by
    simpa only [retainedWord, lowerCallWord_lower, lowerWord] using hc
  have hm : r.castSucc ∈ fixedSupport (topRefreshChoice H (blockWord w false)) (retainedWord w) := by
    apply (mem_fixedSupport _ _ _).mpr
    exact Or.inr ⟨hz, hcoin⟩
  have hu := Finset.ne_empty_of_mem hm
  have hl := (retained_empty_lower H w).not.mp hu
  have hp : pivot (topRefreshChoice H (blockWord w false)) (retainedWord w) hu = r.castSucc := by
    apply (pivot_eq_iff_coin _ _ _ hz hu ?_).mpr hcoin
    rw [retained_pivot_lower H w hl hu]
    exact h.effective _ (pivot_mem _ _ hl)
  have hs : PivotStep (topRefreshChoice H (blockWord w false)) (blockAdvance H w hl) r.castSucc := by
    have hs := advance_pivotStep (topRefreshChoice H (blockWord w false)) (retainedWord w) hu
    rw [hp] at hs
    exact hs
  have hh := first_counting_pivot h.refreshed_above hF hr hs
  exact ⟨hl, hs, hh.2.1, hh.2.2⟩

theorem FirstLowerVisit.counted_iff {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) :
    firstCountsAt r (runTape F.dropLast (ws.map lowerWord)).pivots = true ↔ lowerWord w r = true := by
  rw [firstCountsAt_natural F.dropLast (naturalGamma_dropLast F hF) _ r hr, h.coin,
    Option.some.injEq]

/-- Completed execution supplies an actual stopping block and input
prefix. Its state, counted coin, gamma change and preserved lower prefix
are all identified with the literal scan and block interpreter. -/
theorem completed_counting_opportunity {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (ws : List (BlockIndex n → Bool))
    (hf : (runTape F.dropLast (ws.map lowerWord)).finished = true)
    (hc : firstCountsAt r (runTape F.dropLast (ws.map lowerWord)).pivots = true) :
    ∃ H w rest pre, FirstLowerVisit r F ws H w rest pre ∧
      ws = pre ++ w :: rest ∧
      (deferredScan r F ws).history.length = pre.length + 1 ∧
      (deferredScan r F ws).state =
        topRefreshChoice (runBlocks lowerFirstBlock F pre).terminal (blockWord w false) ∧
      ∃ hl : fixedSupport H.dropLast (lowerWord w) ≠ ∅,
        PivotStep (deferredScan r F ws).state (blockAdvance H w hl) r.castSucc ∧
        1 ≤ (blockAdvance H w hl).gamma r.castSucc ∧
        ∀ j < r.castSucc, (blockAdvance H w hl).gamma j = if j.val = 0 then 1 else 0 := by
  obtain ⟨H, w, rest, pre, hv⟩ := firstLowerVisit_exists r F ws hf
  obtain ⟨hl, hs, hlarge, hbelow⟩ := hv.counting_step hF hr ((hv.counted_iff hF hr).mp hc)
  refine ⟨H, w, rest, pre, hv, hv.decomposition, hv.scan.2, hv.actual_state, hl, ?_, hlarge, hbelow⟩
  rwa [hv.scan.1]

end
end SPLP.Window.Fresh
