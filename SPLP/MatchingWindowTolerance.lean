/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingWindowRuns

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- Equivalence on the identical actual execution prefix, with its points,
corrals, oracle calls, minor counts and major count unchanged. -/
theorem tolerance_completion_iff {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) {η : ℝ} (hη : 0 ≤ η) (hηc : η ≤ c + 1) :
    run.StopsWithTolerance η ↔
      ‖run.point N‖ ^ 2 ≤ inner ℝ (o N (run.point N)) (run.point N) := by
  constructor
  · intro hs
    rcases prefix_gap_dichotomy hc k ho run N le_rfl with hz | hg
    · simp [hz]
    · have hh := hs.2
      linarith only [hg.1, hh, hηc]
  · intro hs
    refine ⟨?_, by linarith⟩
    intro t ht
    have hg := (prefix_nonterminal_gaps hc k ho run t ht).1
    rw [linearOracleGap_eq (ho t (run.point t)).1.1 (ho t (run.point t)).2] at hg
    exact lt_of_le_of_lt hηc hg

theorem run_first_accuracy {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledRun o (start c k) N) {η : ℝ} (hη : 0 ≤ η) (hηc : η ≤ c + 1) :
    ∀ t ≤ N,
      (linearOracleGap (basePolytope (setFunction c k)) (run.point t) ≤ η ↔ t = N) ∧
      ((1 / 2 : ℝ) * ‖run.point t‖ ^ 2 ≤ 1 / 4 ↔ t = N) := by
  have hz := run_terminal_zero hc k ho run
  intro t ht
  by_cases he : t = N
  · subst t
    rw [linearOracleGap_eq (ho N (run.point N)).1.1 (ho N (run.point N)).2, hz]
    simp [hη]
  · have hg := prefix_nonterminal_gaps hc k ho run.toWolfeScheduledPrefix t (lt_of_le_of_ne ht he)
    exact ⟨iff_of_false (not_le_of_gt (lt_of_le_of_lt hηc hg.1)) he,
      iff_of_false (not_le_of_gt hg.2) he⟩

theorem ground_card (k : ℕ) : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
  simp [two_mul]

def exactMinimizerTolerance (k : ℕ) : ℝ := 1 / (16 * (2 * (k : ℝ)) ^ 2)

theorem exactMinimizerTolerance_bounds {c : ℝ} (hc : 10 ≤ c) {k : ℕ} (hk : 0 < k) :
    0 ≤ exactMinimizerTolerance k ∧ exactMinimizerTolerance k ≤ c + 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hd : 0 < (16 : ℝ) * (2 * (k : ℝ)) ^ 2 := by positivity
  have hb : (1 : ℝ) ≤ 16 * (2 * (k : ℝ)) ^ 2 := by nlinarith
  refine ⟨by unfold exactMinimizerTolerance; positivity, ?_⟩
  have hh : exactMinimizerTolerance k ≤ 1 := (div_le_one hd).mpr hb
  linarith

/-- Literal n=2k specialization of the printed exact-minimizer tolerance. -/
theorem exactMinimizerTolerance_formula (k : ℕ) :
    exactMinimizerTolerance k = 1 / (16 * (Fintype.card (Fin k ⊕ Fin k) : ℝ) ^ 2) := by
  rw [ground_card]
  simp [exactMinimizerTolerance]

/-- Proposition `prop:windowgap` on the literal matching base,
with every call-varying vertex linopt and the actual execution semantics. -/
theorem window_gap {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) :
    (∃ N < Fintype.card (Window.StateCode k), Nonempty (WolfeScheduledRun o (start c k) N)) ∧
    IsLeast ((fun y : Space k => (1 / 2 : ℝ) * ‖y‖ ^ 2) '' basePolytope (setFunction c k)) 0 ∧
    (∀ N (run : WolfeScheduledPrefix o (start c k) N) t, t < N →
      c + 1 < linearOracleGap (basePolytope (setFunction c k)) (run.point t) ∧
        (1 / 4 : ℝ) < (1 / 2 : ℝ) * ‖run.point t‖ ^ 2) ∧
    (∀ N (run : WolfeScheduledPrefix o (start c k) N) η, 0 ≤ η → η ≤ c + 1 →
      (run.StopsWithTolerance η ↔ ‖run.point N‖ ^ 2 ≤ inner ℝ (o N (run.point N)) (run.point N))) ∧
    (∀ N (run : WolfeScheduledRun o (start c k) N) η, 0 ≤ η → η ≤ c + 1 →
      run.point N = 0 ∧ ∀ t ≤ N,
        (linearOracleGap (basePolytope (setFunction c k)) (run.point t) ≤ η ↔ t = N) ∧
        ((1 / 2 : ℝ) * ‖run.point t‖ ^ 2 ≤ 1 / 4 ↔ t = N)) := by
  refine ⟨termination hc k ho, minimum_objective_zero (by linarith) k,
    fun _ run t ht => prefix_nonterminal_gaps hc k ho run t ht,
    fun _ run _ hη hηc => tolerance_completion_iff hc k ho run hη hηc, ?_⟩
  intro N run η hη hηc
  exact ⟨run_terminal_zero hc k ho run, run_first_accuracy hc k ho run hη hηc⟩

theorem exact_minimizer_tolerance {c : ℝ} (hc : 10 ≤ c) {k : ℕ} (hk : 0 < k)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t))
    {N : ℕ} (run : WolfeScheduledPrefix o (start c k) N) :
    run.StopsWithTolerance (1 / (16 * (Fintype.card (Fin k ⊕ Fin k) : ℝ) ^ 2)) ↔
      ‖run.point N‖ ^ 2 ≤ inner ℝ (o N (run.point N)) (run.point N) := by
  rw [← exactMinimizerTolerance_formula]
  exact tolerance_completion_iff hc k ho run (exactMinimizerTolerance_bounds hc hk).1
    (exactMinimizerTolerance_bounds hc hk).2

end
end SPLP.MatchingWindow
