/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowLowerBlockStep

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- A literal first-effective lower call inside the upper block execution.
`pre` consists exactly of the earlier blocks, all with higher lower pivots.
`H` is the full state before the stopping block's optional top refresh. -/
inductive FirstLowerVisit {n : ℕ} (r : Fin n) : Rows (Fin (n + 1)) →
    List (BlockIndex n → Bool) → Rows (Fin (n + 1)) → (BlockIndex n → Bool) →
    List (BlockIndex n → Bool) → List (BlockIndex n → Bool) → Prop
  | stop (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) (ws : List (BlockIndex n → Bool))
      (he : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r) :
      FirstLowerVisit r F (w :: ws) F w ws []
  | step {F : Rows (Fin (n + 1))} {w : BlockIndex n → Bool} {ws : List (BlockIndex n → Bool)}
      {H : Rows (Fin (n + 1))} {v : BlockIndex n → Bool}
      {rest pre : List (BlockIndex n → Bool)}
      (hl : fixedSupport F.dropLast (lowerWord w) ≠ ∅)
      (hr : r < pivot F.dropLast (lowerWord w) hl)
      (tail : FirstLowerVisit r (blockAdvance F w hl) ws H v rest pre) :
      FirstLowerVisit r F (w :: ws) H v rest (w :: pre)

theorem FirstLowerVisit.decomposition {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    ws = pre ++ w :: rest := by
  induction h with
  | stop => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

theorem FirstLowerVisit.effective {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    ∀ j ∈ fixedSupport H.dropLast (lowerWord w), j ≤ r := by
  induction h with
  | stop _ _ _ he => exact he
  | step _ _ _ ih => exact ih

/-- Completed lower executions always reach a first-effective call;
this is not inferred from a default index on exhausted input. -/
theorem firstLowerVisit_exists {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool))
    (hf : (runTape F.dropLast (ws.map lowerWord)).finished = true) :
    ∃ H w rest pre, FirstLowerVisit r F ws H w rest pre := by
  induction ws generalizing F with
  | nil => simp only [List.map_nil, runTape, Bool.false_eq_true] at hf
  | cons w ws ih =>
    by_cases hl : fixedSupport F.dropLast (lowerWord w) = ∅
    · exact ⟨F, w, ws, [], FirstLowerVisit.stop F w ws (by simp [hl])⟩
    · by_cases hr : pivot F.dropLast (lowerWord w) hl ≤ r
      · exact ⟨F, w, ws, [], FirstLowerVisit.stop F w ws
          (fun j hj => (pivot_max _ _ hl j hj).trans hr)⟩
      · have hn : (runTape (blockAdvance F w hl).dropLast (ws.map lowerWord)).finished = true := by
          rw [blockAdvance_dropLast]
          simpa only [List.map_cons, runTape, dif_neg hl] using hf
        obtain ⟨H, v, rest, pre, ht⟩ := ih _ hn
        exact ⟨H, v, rest, w :: pre, FirstLowerVisit.step hl (lt_of_not_ge hr) ht⟩

theorem FirstLowerVisit.coin {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    firstEffectiveCoin r F.dropLast (ws.map lowerWord) = some (lowerWord w r) := by
  induction h with
  | stop F w ws he => exact firstEffectiveCoin_effective r F.dropLast _ _ he
  | step hl hr ht ih =>
    rw [List.map_cons, firstEffectiveCoin, dif_neg hl, if_neg (not_le_of_gt hr)]
    rwa [blockAdvance_dropLast] at ih

/-- The upper scan retains precisely the first-effective call's refresh,
and the revealed history has exactly one entry per block through that call. -/
theorem FirstLowerVisit.scan {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre) :
    (deferredScan r F ws).state = topRefreshChoice H (blockWord w false) ∧
      (deferredScan r F ws).history.length = pre.length + 1 := by
  induction h with
  | stop F w ws he =>
    rw [deferredScan_effective r F w ws he]
    exact ⟨rfl, rfl⟩
  | step hl hr ht ih =>
    rw [deferredScan_higher r _ _ _ hl hr]
    refine ⟨ih.1, ?_⟩
    simpa only [List.length_cons, Nat.add_assoc] using congrArg (fun k => k + 1) ih.2

end
end SPLP.Window.Fresh
