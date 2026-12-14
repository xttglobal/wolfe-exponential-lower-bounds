/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphBundle
import SPLP.WindowFreshPhaseComposition

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

private theorem expectation_congr_instances {ι : Type} {s t : Fintype ι}
    {d e : DecidableEq ι} (b : ℝ) (f g : (ι → Bool) → ℝ) (h : ∀ w, f w = g w) :
    @FiniteCoins.expectation ι s d b f = @FiniteCoins.expectation ι t e b g := by
  cases Subsingleton.elim s t
  cases Subsingleton.elim d e
  exact congrArg (@FiniteCoins.expectation ι s d b) (funext h)

private theorem expectation_swap {ι κ : Type} {s : Fintype ι} {t : Fintype κ}
    {d : DecidableEq ι} {e : DecidableEq κ} (b p : ℝ) (f : (ι → Bool) → (κ → Bool) → ℝ) :
    @FiniteCoins.expectation ι s d b (fun u => @FiniteCoins.expectation κ t e p (fun v => f u v)) =
    @FiniteCoins.expectation κ t e p (fun v => @FiniteCoins.expectation ι s d b (fun u => f u v)) :=
  @FiniteCoins.expectation_comm ι κ s d t e b p f

def blockSplit (I : ℕ → Type) (q n : ℕ) :
    BlockIndex I (q + 1) n ≃ Sum (I n) (BlockIndex I q (n + 1)) := Equiv.refl _

/-- Reindex explicitly instead of reducing finite function enumerations. -/
theorem expectation_block_succ (b : ℝ) (I : ℕ → Type) [∀ n, Fintype (I n)]
    (q n : ℕ) (f : (BlockIndex I (q + 1) n → Bool) → ℝ) :
    FiniteCoins.expectation b f = FiniteCoins.expectation b (fun B : I n → Bool =>
      FiniteCoins.expectation b (fun Bs : BlockIndex I q (n + 1) → Bool => f (Sum.elim B Bs))) := by
  rw [FiniteCoins.expectation_coordinate_equiv b (blockSplit I q n),
    FiniteCoins.expectation_sum_coordinates b]
  rfl

def bundleExpectation (b : ℝ) (q n : ℕ) (f : ℕ → ℝ) : ℝ :=
  FiniteCoins.expectation b (fun B : Sources q n → Bool =>
    FiniteCoins.expectation (b ^ 2) (fun C : Edges q n → Bool => f (bundleLength q n B C)))

theorem bundleExpectation_zero (b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bundleExpectation b 0 n f = f 0 := by
  simp [bundleExpectation, bundleLength, FiniteCoins.selectedEdgeCount,
    Sources, Edges, BlockIndex, FiniteCoins.expectation_const]

/-- Regroup independent source and edge coordinates; the equality holds
for every observable, not only for means or tails. -/
theorem bundleExpectation_succ (b : ℝ) (q n : ℕ) (f : ℕ → ℝ) :
    bundleExpectation b (q + 1) n f = explicitGraphExpectation b n
      (fun s => bundleExpectation b q (n + 1) (fun rest => f (s.1 + rest))) := by
  unfold bundleExpectation explicitGraphExpectation
  rw [expectation_block_succ b Fin q n]
  apply expectation_congr_instances
  intro B
  simp_rw [expectation_block_succ (b ^ 2) Edge q n]
  rw [expectation_swap b (b ^ 2)]
  apply expectation_congr_instances
  intro C
  apply expectation_congr_instances
  intro Bs
  apply expectation_congr_instances
  intro Cs
  rw [bundleLength_succ]

theorem bundleExpectation_eq (b : ℝ) (q n : ℕ) (f : ℕ → ℝ) :
    bundleExpectation b q n f = Fresh.graphPhasesExpectation b q n f := by
  induction q generalizing n f with
  | zero => exact bundleExpectation_zero b n f
  | succ q ih =>
    rw [bundleExpectation_succ, Fresh.graphPhasesExpectation]
    congr 1
    funext s
    exact ih (n + 1) (fun rest => f (s.1 + rest))

end
end SPLP.Window.GraphComparison
