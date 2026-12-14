/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFastPhaseAtom

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- q complete phases cost at least q calls, so equality of payoffs above
that threshold suffices. No probability-positivity premise is needed. -/
theorem freshPhases_congr_above (b : ℝ) (q n : ℕ) (F : Rows (Fin (n + 1)))
    (f g : ℕ → ℝ) (hfg : ∀ t, q ≤ t → f t = g t) :
    freshPhasesExpectation b q n F f = freshPhasesExpectation b q n F g := by
  induction q generalizing n f g with
  | zero => exact hfg 0 le_rfl
  | succ q ih =>
    simp only [freshPhasesExpectation]
    apply congrArg (FiniteCoins.expectation b)
    funext w
    apply ih
    intro t ht
    apply hfg
    have hd := (sample_duration_bounds n F w).1
    omega

/-- All phases must stop on their first call to attain the fastest cost.
Uniformity over natural entry rows removes any independence assumption
about the history-dependent phase costs. -/
theorem freshPhases_fastest_atom (b : ℝ) (q n : ℕ) (F : Rows (Fin (n + 1)))
    (hF : NaturalGamma F) :
    freshPhasesExpectation b q n F (fun t => if t = q then 1 else 0) =
      (1 - b) ^ (q * n + q.choose 2) := by
  induction q generalizing n with
  | zero => simp [freshPhasesExpectation]
  | succ q ih =>
    rw [freshPhasesExpectation]
    have hstep (w : CoinIndex n → Bool) :
        freshPhasesExpectation b q (n + 1) (sample n F w).terminal.grow
          (fun rest => if duration n F w + rest = q + 1 then (1 : ℝ) else 0) =
        if duration n F w = 1 then (1 - b) ^ (q * (n + 1) + q.choose 2) else 0 := by
      by_cases hd : duration n F w = 1
      · simp only [hd, if_true]
        have he : (fun rest : ℕ => if 1 + rest = q + 1 then (1 : ℝ) else 0) =
            fun rest => if rest = q then 1 else 0 := by
          funext rest
          have hh : 1 + rest = q + 1 ↔ rest = q := by omega
          simp only [hh]
        rw [he]
        exact ih (n + 1) _ (naturalGamma_grow _)
      · rw [if_neg hd]
        calc
          _ = freshPhasesExpectation b q (n + 1) (sample n F w).terminal.grow (fun _ => 0) := by
            apply freshPhases_congr_above
            intro rest hr
            have hb := (sample_duration_bounds n F w).1
            have hn : duration n F w + rest ≠ q + 1 := by omega
            exact if_neg hn
          _ = 0 := freshPhasesExpectation_const b 0 _ _ _
    simp_rw [hstep]
    rw [FiniteCoins.expectation_indicator_const, natural_phase_one_atom b F hF, ← pow_add]
    congr 1
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    ring

/-- Exact fastest-run mass for the actual independent call-coordinate
sample. Formal q is printed k-1; includes q=0,1 and b=0,1. -/
theorem freshCost_fastest_atom (b : ℝ) (q : ℕ) :
    FiniteCoins.mass b (fun w : AllRunCoinIndex q → Bool => freshCost q w = q + 1) =
      (1 - b) ^ q.choose 2 := by
  let f : ℕ → ℝ := fun t => if t = q + 1 then 1 else 0
  have hm : FiniteCoins.mass b (fun w : AllRunCoinIndex q → Bool => freshCost q w = q + 1) =
      FiniteCoins.expectation b (fun w => f (freshCost q w)) := by
    unfold FiniteCoins.mass FiniteCoins.expectation f
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : freshCost q w = q + 1 <;> simp [h]
  rw [hm, freshCost_expectation b q f]
  dsimp only [f]
  have he : (fun rest : ℕ => if 1 + rest = q + 1 then (1 : ℝ) else 0) =
      fun rest => if rest = q then 1 else 0 := by
    funext rest
    have hh : 1 + rest = q + 1 ↔ rest = q := by omega
    simp only [hh]
  rw [he, freshPhases_fastest_atom b q 0 _ (naturalGamma_grow _)]
  simp

end
end SPLP.Window.Fresh
