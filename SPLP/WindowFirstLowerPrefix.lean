/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFirstLowerVisit

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Before the stopping call, the specified prefix has not grown and its
literal block interpreter has exactly the state carried by the visit. -/
theorem FirstLowerVisit.prefix {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    (runBlocks lowerFirstBlock F pre).terminal = H ∧
      (runBlocks lowerFirstBlock F pre).finished = false := by
  induction h with
  | stop => exact ⟨rfl, rfl⟩
  | step hl _ _ ih =>
    simpa only [runBlocks, Result.join, blockOutcome_unfinished _ _ hl,
      Bool.false_eq_true, if_false, blockAdvance_terminal _ _ hl] using ih

theorem FirstLowerVisit.lower_prefix {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    (runTape F.dropLast (pre.map lowerWord)).terminal = H.dropLast ∧
      (runTape F.dropLast (pre.map lowerWord)).finished = false := by
  have hh := lowerFirstBlocks_dropLast F pre
  change (runBlocks lowerFirstBlock F pre).dropLast = runTape F.dropLast (pre.map lowerWord) at hh
  rw [← hh]
  exact ⟨congrArg Rows.dropLast h.prefix.1, h.prefix.2⟩

theorem abovePath_trans {n : ℕ} {r : Fin n} {F G H : Rows (Fin n)}
    (h : AbovePath r F G) (tail : AbovePath r G H) : AbovePath r F H := by
  induction h with
  | nil => exact tail
  | step ν hr hs _ ih => exact AbovePath.step ν hr hs (ih tail)

theorem advance_pivotStep {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool)
    (he : fixedSupport F τ ≠ ∅) : PivotStep F (advance F τ he) (pivot F τ he) :=
  ⟨fixedSupport F τ, pivot_mem F τ he, pivot_max F τ he, fixedSupport_admissible F τ, rfl⟩

theorem refreshChoice_above {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) : AbovePath r.castSucc F (topRefreshChoice F τ) := by
  by_cases ht : Fin.last n ∈ fixedSupport F τ
  · rw [topRefreshChoice, dif_pos ht]
    exact AbovePath.step (Fin.last n) (Fin.castSucc_lt_last r)
      ⟨_, ht, fun j _ => Fin.le_last j, fixedSupport_admissible F τ, rfl⟩ (AbovePath.nil _)
  · rw [topRefreshChoice, dif_neg ht]
    exact AbovePath.nil F

theorem blockAdvance_above {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (w : BlockIndex n → Bool) (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅)
    (hr : r < pivot F.dropLast (lowerWord w) hl) : AbovePath r.castSucc F (blockAdvance F w hl) := by
  apply abovePath_trans (refreshChoice_above r F (blockWord w false))
  have hu := (retained_empty_lower F w).not.mpr hl
  refine AbovePath.step (pivot _ _ hu) ?_ (advance_pivotStep _ _ hu) (AbovePath.nil _)
  rw [retained_pivot_lower F w hl hu]
  exact hr

theorem FirstLowerVisit.above {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    AbovePath r.castSucc F H := by
  induction h with
  | stop => exact AbovePath.nil _
  | step hl hr _ ih => exact abovePath_trans (blockAdvance_above r _ _ hl hr) ih

theorem FirstLowerVisit.refreshed_above {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    AbovePath r.castSucc F (topRefreshChoice H (blockWord w false)) :=
  abovePath_trans h.above (refreshChoice_above r H (blockWord w false))

/-- The scan's stopping state is the actual optional refresh following
the uniquely specified input prefix; no independent replacement state is used. -/
theorem FirstLowerVisit.actual_state {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    (deferredScan r F ws).state =
      topRefreshChoice (runBlocks lowerFirstBlock F pre).terminal (blockWord w false) := by
  rw [h.prefix.1]
  exact h.scan.1

end
end SPLP.Window.Fresh
