/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphCoordinates
import SPLP.WindowPhaseGraphComparison
import SPLP.FiniteCoinLinear

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

/-- The manuscript's explicit independent source and ordered-edge sample. -/
def explicitGraphExpectation (b : ℝ) (n : ℕ) (f : ℕ × ℕ → ℝ) : ℝ :=
  FiniteCoins.expectation b (fun sources : Fin n → Bool =>
    FiniteCoins.expectation (b ^ 2) (fun edges : Edge n → Bool => f (graphStatistics sources edges)))

theorem explicitGraphExpectation_zero (b : ℝ) (f : ℕ × ℕ → ℝ) :
    explicitGraphExpectation b 0 f = f (1, 0) := by
  simp [explicitGraphExpectation, graphStatistics, selectedEdges, FiniteCoins.wordCount,
    FiniteCoins.expectation_const]

theorem explicitGraphExpectation_succ (b : ℝ) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    explicitGraphExpectation b (n + 1) f = explicitGraphExpectation b n (layerExpectation b f) := by
  unfold explicitGraphExpectation
  rw [FiniteCoins.expectation_split b (FiniteCoins.lastWordEquiv n) (FiniteCoins.extendLastWord_weight b)]
  apply congrArg (FiniteCoins.expectation b)
  funext sources
  change FiniteCoins.expectation b (fun B : Unit → Bool =>
    FiniteCoins.expectation (b ^ 2) (fun edges : Edge (n + 1) → Bool =>
      f (graphStatistics (FiniteCoins.extendLastWord sources B) edges))) = _
  simp_rw [expectation_edges_extend (b ^ 2) n]
  rw [FiniteCoins.expectation_comm]
  apply congrArg (FiniteCoins.expectation (b ^ 2))
  funext old
  have hi (B : Unit → Bool) :
      FiniteCoins.expectation (b ^ 2) (fun incoming : Fin n → Bool =>
        f (graphStatistics (FiniteCoins.extendLastWord sources B) (extendEdges old incoming))) =
      FiniteCoins.binomialExpectation (b ^ 2) (FiniteCoins.wordCount sources)
        (fun c => f ((graphStatistics sources old).1 + (B ()).toNat + c,
          (graphStatistics sources old).2 + (B ()).toNat)) := by
    simp only [graphStatistics_extend]
    exact FiniteCoins.selectedCount_expectation (b ^ 2) n sources
      (fun c => f ((graphStatistics sources old).1 + (B ()).toNat + c,
        (graphStatistics sources old).2 + (B ()).toNat))
  simp_rw [hi]
  rw [FiniteCoins.expectation_unit]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, layerExpectation, graphStatistics]

/-- Full joint law identity, retaining both graph size and source count. -/
theorem explicitGraphExpectation_eq (b : ℝ) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    explicitGraphExpectation b n f = graphExpectation b n f := by
  induction n generalizing f with
  | zero => exact explicitGraphExpectation_zero b f
  | succ n ih => rw [explicitGraphExpectation_succ, graphExpectation, ih]

/-- The actual natural phase dominates the printed independent graph
for all increasing two-statistic payoffs. -/
theorem phase_explicitGraph_expectation {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (F : Rows (Fin (n + 1))) (hF : NaturalGamma F)
    (f : ℕ × ℕ → ℝ) (hf : Monotone f) :
    explicitGraphExpectation b n f ≤
      FiniteCoins.expectation b (fun w => f (Fresh.phaseStatistics (Fresh.sample n F w))) := by
  rw [explicitGraphExpectation_eq]
  exact Fresh.phase_graph_expectation hb hb1 n F hF f hf

end
end SPLP.Window.GraphComparison
