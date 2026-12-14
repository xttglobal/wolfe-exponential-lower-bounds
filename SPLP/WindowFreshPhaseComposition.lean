/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphPhaseTail

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Fresh independent phase samples, retaining the actual terminal rows
as the next phase's entry. There is no assumption that phase costs are
independent of the earlier costs. -/
def freshPhasesExpectation (b : ℝ) : (q n : ℕ) → Rows (Fin (n + 1)) → (ℕ → ℝ) → ℝ
  | 0, _, _, f => f 0
  | q + 1, n, F, f => FiniteCoins.expectation b (fun w : CoinIndex n → Bool =>
      freshPhasesExpectation b q (n + 1) (sample n F w).terminal.grow
        (fun rest => f (duration n F w + rest)))

/-- Independent printed graph comparisons for successive phase sizes. -/
def graphPhasesExpectation (b : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | q + 1, n, f => GraphComparison.explicitGraphExpectation b n
      (fun s => graphPhasesExpectation b q (n + 1) (fun rest => f (s.1 + rest)))

theorem explicitGraph_payoff_mono {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (f g : ℕ × ℕ → ℝ) (h : ∀ s, f s ≤ g s) :
    GraphComparison.explicitGraphExpectation b n f ≤ GraphComparison.explicitGraphExpectation b n g := by
  rw [GraphComparison.explicitGraphExpectation_eq, GraphComparison.explicitGraphExpectation_eq]
  exact GraphComparison.graphExpectation_mono hb hb1 n f g h

theorem graphPhasesExpectation_mono {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (q n : ℕ) (f g : ℕ → ℝ) (h : ∀ x, f x ≤ g x) :
    graphPhasesExpectation b q n f ≤ graphPhasesExpectation b q n g := by
  induction q generalizing n f g with
  | zero => exact h 0
  | succ q ih =>
    apply explicitGraph_payoff_mono hb hb1 n
    intro s
    exact ih (n + 1) _ _ (fun rest => h (s.1 + rest))

theorem graphPhasesExpectation_const (b c : ℝ) (q n : ℕ) :
    graphPhasesExpectation b q n (fun _ => c) = c := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
    simp only [graphPhasesExpectation, ih, GraphComparison.explicitGraphExpectation_eq,
      GraphComparison.graphExpectation_const]

theorem freshPhasesExpectation_const (b c : ℝ) (q n : ℕ) (F : Rows (Fin (n + 1))) :
    freshPhasesExpectation b q n F (fun _ => c) = c := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih => simp only [freshPhasesExpectation, ih, FiniteCoins.expectation_const]

/-- Uniform phase comparison composes despite history-dependent actual
entry rows. The comparison graphs are independent across phases. -/
theorem freshPhases_graph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (q n : ℕ) (F : Rows (Fin (n + 1))) (hF : NaturalGamma F)
    (f : ℕ → ℝ) (hf : Monotone f) :
    graphPhasesExpectation b q n f ≤ freshPhasesExpectation b q n F f := by
  induction q generalizing n f with
  | zero => exact le_rfl
  | succ q ih =>
    let g := fun s : ℕ × ℕ => graphPhasesExpectation b q (n + 1) (fun rest => f (s.1 + rest))
    have hg : Monotone g := by
      intro s t hst
      apply graphPhasesExpectation_mono hb hb1 q (n + 1)
      intro rest
      exact hf (Nat.add_le_add_right hst.1 rest)
    have hp := GraphComparison.phase_explicitGraph_expectation hb hb1 n F hF g hg
    apply hp.trans
    apply FiniteCoins.expectation_mono hb hb1
    intro w
    exact ih (n + 1) (sample n F w).terminal.grow (naturalGamma_grow _)
      (fun rest => f (duration n F w + rest)) (fun a c hac => hf (Nat.add_le_add_left hac _))

/-- Including the initial insertion, the recursive fresh-phase process
dominates the independent sum of the printed phase graphs. A separate
literal Wolfe-run realization supplies its algorithmic interpretation. -/
theorem initial_freshPhases_graph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (k : ℕ) (f : ℕ → ℝ) (hf : Monotone f) :
    graphPhasesExpectation b k 0 (fun rest => f (1 + rest)) ≤
      freshPhasesExpectation b k 0 Rows.empty.grow (fun rest => f (1 + rest)) :=
  freshPhases_graph_expectation hb hb1 k 0 Rows.empty.grow (naturalGamma_grow _)
    (fun rest => f (1 + rest)) (fun a c hac => hf (Nat.add_le_add_left hac 1))

end
end SPLP.Window.Fresh
