/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFastRunAtom
import SPLP.MatchingFreshAccuracyTail

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

theorem sources_card (q n : ℕ) : Fintype.card (Sources q n) = q * n + q.choose 2 := by
  induction q generalizing n with
  | zero => simp [Sources, BlockIndex]
  | succ q ih =>
    change Fintype.card (Sum (Fin n) (Sources q (n + 1))) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    ring

/-- The graph attains the fastest count precisely when all sources vanish;
the edge coins are then irrelevant. -/
theorem bundleLength_fastest_iff (q n : ℕ) (B : Sources q n → Bool)
    (C : Edges q n → Bool) : bundleLength q n B C = q ↔ ∀ i, B i = false := by
  constructor
  · intro he i
    have hs : ∑ j, (B j).toNat = 0 := by unfold bundleLength at he; omega
    have hi : (B i).toNat = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp hs i (Finset.mem_univ _)
    cases h : B i <;> simp_all
  · intro hB
    simp [bundleLength, FiniteCoins.selectedEdgeCount, hB]

theorem bundle_fastest_atom (b : ℝ) (q : ℕ) :
    FiniteCoins.expectation b (fun B : Sources q 0 → Bool =>
      FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool => 1 + bundleLength q 0 B C = q + 1)) =
      (1 - b) ^ q.choose 2 := by
  have he (B : Sources q 0 → Bool) :
      FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool => 1 + bundleLength q 0 B C = q + 1) =
        if ∀ i, B i = false then 1 else 0 := by
    rw [FiniteCoins.mass_eq_expectation_indicator]
    have hcond (C : Edges q 0 → Bool) : 1 + bundleLength q 0 B C = q + 1 ↔ ∀ i, B i = false := by
      rw [show 1 + bundleLength q 0 B C = q + 1 ↔ bundleLength q 0 B C = q by omega,
        bundleLength_fastest_iff]
    simp only [hcond, FiniteCoins.expectation_const]
  simp_rw [he]
  rw [FiniteCoins.expectation_all_false, sources_card]
  simp

end
end SPLP.Window.GraphComparison

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- Exact fastest-run atom of the fresh-tie appendix for the literal
matching run. Pair orientations are the original independent fresh coins. -/
theorem fresh_fastest_atom (b : ℝ) (q : ℕ) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool => freshDuration q w = q + 1) =
      (1 - b) ^ q.choose 2 := Window.Fresh.freshCost_fastest_atom b q

theorem fresh_graph_fastest_atom (b : ℝ) (q : ℕ) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool => freshDuration q w = q + 1) =
      FiniteCoins.expectation b (fun B : Window.GraphComparison.Sources q 0 → Bool =>
        FiniteCoins.mass (b ^ 2) (fun C : Window.GraphComparison.Edges q 0 → Bool =>
          1 + Window.GraphComparison.bundleLength q 0 B C = q + 1)) := by
  rw [fresh_fastest_atom, Window.GraphComparison.bundle_fastest_atom]

end
end SPLP.MatchingWindow
