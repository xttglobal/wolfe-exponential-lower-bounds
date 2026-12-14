/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshPhaseComposition
import SPLP.WindowFreshSampleLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Integrate a complete phase while retaining its terminal rows and
the independent continuation. No natural-entry condition is needed. -/
theorem freshPhasesExpectation_phase (b : ℝ) (q n : ℕ)
    (F : Rows (Fin (n + 1))) (f : ℕ → ℝ) :
    freshPhasesExpectation b (q + 1) n F f =
      phaseExpectation b F (fun out =>
        freshPhasesExpectation b q (n + 1) out.terminal.grow
          (fun rest => f (out.pivots.length + 1 + rest))) :=
  sample_expectation b F (fun out =>
    freshPhasesExpectation b q (n + 1) out.terminal.grow
      (fun rest => f (out.pivots.length + 1 + rest)))

/-- The recursive fresh-phase value satisfies the actual one-call
recursion: an empty support grows the window, and a nonempty support
replaces its greatest pivot. This continuation identity is the small
interface for comparison with a finite per-call random schedule. -/
theorem freshPhasesExpectation_call (b : ℝ) (q n : ℕ)
    (F : Rows (Fin (n + 1))) (f : ℕ → ℝ) :
    freshPhasesExpectation b (q + 1) n F f =
      FiniteCoins.expectation b (fun word : Fin (n + 1) → Bool =>
        if he : fixedSupport F word = ∅ then
          freshPhasesExpectation b q (n + 1) F.grow (fun rest => f (1 + rest))
        else
          freshPhasesExpectation b (q + 1) n (advance F word he)
            (fun rest => f (1 + rest))) := by
  rw [freshPhasesExpectation_phase, phaseExpectation_call]
  apply congrArg (FiniteCoins.expectation b)
  funext word
  by_cases he : fixedSupport F word = ∅
  · simp only [runTape, dif_pos he, Result.join, ↓reduceIte,
      List.length_nil, Nat.zero_add, phaseExpectation_const]
  · simp only [runTape, dif_neg he, Result.join, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.length_cons]
    rw [freshPhasesExpectation_phase]
    apply congrArg (phaseExpectation b (advance F word he))
    funext out
    apply congrArg (freshPhasesExpectation b q (n + 1) out.terminal.grow)
    funext rest
    congr 1
    omega

end
end SPLP.Window.Fresh
