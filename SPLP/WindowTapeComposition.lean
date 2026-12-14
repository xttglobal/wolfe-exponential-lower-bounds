/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockExecution

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Resume an exhausted prefix; a completed prefix ignores the continuation. -/
def Result.join {n : ℕ} (a b : Result n) : Result n :=
  if a.finished then a else ⟨b.terminal, a.pivots ++ b.pivots, b.finished⟩

theorem runTape_append {n : ℕ} (F : Rows (Fin n)) (xs ys : List (Fin n → Bool)) :
    runTape F (xs ++ ys) = (runTape F xs).join (runTape (runTape F xs).terminal ys) := by
  induction xs generalizing F with
  | nil => simp [runTape, Result.join]
  | cons τ xs ih =>
    by_cases he : fixedSupport F τ = ∅
    · simp [runTape, he, Result.join]
    · simp only [List.cons_append, runTape, dif_neg he, ih]
      cases hh : (runTape (advance F τ he) xs).finished <;>
        simp [Result.join, hh]

/-- Remove top pivots while retaining the exact terminal lower rows. -/
def Result.dropLast {n : ℕ} (out : Result (n + 1)) : Result n :=
  ⟨out.terminal.dropLast, out.pivots.filterMap (Fin.lastCases none some), out.finished⟩

theorem Result.dropLast_join {n : ℕ} (a b : Result (n + 1)) :
    (a.join b).dropLast = a.dropLast.join b.dropLast := by
  cases hh : a.finished <;> simp [Result.join, Result.dropLast, hh, List.filterMap_append]

theorem dropLast_prependTop {n : ℕ} (out : Result (n + 1)) :
    (prependTop out).dropLast = out.dropLast := by
  simp [Result.dropLast, prependTop]

end
end SPLP.Window.Fresh
