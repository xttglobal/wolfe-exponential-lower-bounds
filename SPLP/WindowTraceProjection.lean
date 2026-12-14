/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTraceSampleLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Remove exactly the calls whose pivot is the top coordinate. -/
def lowerSnapshot {n : ℕ} (s : CallSnapshot (n + 1)) : Option (CallSnapshot n) :=
  if Fin.last n ∈ s.2 then none else some (s.1.dropLast, dropSupport s.2)

def TracedResult.dropLast {n : ℕ} (out : TracedResult (n + 1)) : TracedResult n :=
  ⟨out.result.dropLast, out.history.filterMap lowerSnapshot⟩

theorem TracedResult.dropLast_join {n : ℕ} (a c : TracedResult (n + 1)) :
    (a.join c).dropLast = a.dropLast.join c.dropLast := by
  cases ha : a.result.finished <;>
    simp [TracedResult.dropLast, TracedResult.join,
      Result.dropLast, Result.join, ha, List.filterMap_append]

theorem traceCall_top {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) :
    (traceCall F τ).result = ⟨topRefreshChoice F τ, [Fin.last n], false⟩ := by
  simpa only [traceCall, runTape, prependTop] using runTape_cons_top F τ [] ht

theorem serialTraceBlock_lower_history {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) :
    (serialTraceBlock F w).history.filterMap lowerSnapshot =
      [((serialBlock F w).beforeLower.dropLast, dropSupport (serialBlock F w).support)] := by
  by_cases ht : TopSelected F w
  · have hr := traceCall_top F (blockWord w false) ht
    have hs := support_after_top_refresh F (blockWord w false) (blockWord w true) ht
    have hn : Fin.last n ∉ fixedSupport (topRefreshChoice F (blockWord w false)) (blockWord w true) := by
      rw [hs]
      simp
    have htape : runCallTrace F [blockWord w false, blockWord w true] =
        (traceCall F (blockWord w false)).join
          (traceCall (topRefreshChoice F (blockWord w false)) (blockWord w true)) := by
      change (traceCall F (blockWord w false)).join
        (runCallTrace (traceCall F (blockWord w false)).result.terminal [blockWord w true]) = _
      rw [runCallTrace_singleton, hr]
    simp only [serialTraceBlock, blockTape, if_pos ht, htape, TracedResult.join,
      hr, Bool.false_eq_true, ↓reduceIte, serialBlock, dif_pos ht]
    simp [traceCall, lowerSnapshot, show Fin.last n ∈ fixedSupport F (blockWord w false) from ht, hn]
  · simp [serialTraceBlock, blockTape, ht, runCallTrace_singleton, traceCall,
      serialBlock, lowerSnapshot, show Fin.last n ∉ fixedSupport F (blockWord w false) from ht]

theorem lowerTraceBlock_dropLast {n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) :
    (lowerTraceBlock F w).dropLast = traceCall F.dropLast (fun i => blockWord w true i.castSucc) := by
  apply TracedResult.ext
  · change (lowerTraceBlock F w).result.dropLast = _
    rw [lowerTraceBlock_result, lowerFirstBlock_dropLast]
    rfl
  · change (serialTraceBlock F (reorderBlock F w)).history.filterMap lowerSnapshot = _
    rw [serialTraceBlock_lower_history, serialBlock_reorder]
    simp only [lowerFirstBlock, refreshChoice_dropLast, traceCall]
    congr 2
    ext i
    simp

/-- Full lower execution, including every entering row/support pair and
the growth call, is a deterministic projection of the upper trace. -/
theorem lowerTraceBlocks_dropLast {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) :
    (runTraceBlocks lowerTraceBlock F ws).dropLast =
      runCallTrace F.dropLast (ws.map (fun w i => blockWord w true i.castSucc)) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    have hr := congrArg (fun out : TracedResult n => out.result.terminal) (lowerTraceBlock_dropLast F w)
    change (lowerTraceBlock F w).result.terminal.dropLast = _ at hr
    simp only [runTraceBlocks, TracedResult.dropLast_join, List.map_cons]
    rw [ih, hr, lowerTraceBlock_dropLast]
    rfl

end
end SPLP.Window.Fresh
