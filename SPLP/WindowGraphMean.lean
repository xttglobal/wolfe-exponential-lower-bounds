/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshPhaseComposition

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

/-- The full affine binomial moment keeps the induction closed under
the unit shift, avoiding any enumeration of the sample space. -/
theorem binomialExpectation_affine (p a c : ℝ) (m : ℕ) :
    binomialExpectation p m (fun x => a * (x : ℝ) + c) = a * (m : ℝ) * p + c := by
  induction m generalizing c with
  | zero => simp [binomialExpectation_zero]
  | succ m ih =>
    rw [binomialExpectation_succ]
    have h : (fun x : ℕ => a * ((x + 1 : ℕ) : ℝ) + c) =
        (fun x : ℕ => a * (x : ℝ) + (a + c)) := by
      funext x
      push_cast
      ring
    rw [h, ih, ih]
    push_cast
    ring

end
end SPLP.FiniteCoins

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

def phaseMean (b : ℝ) (n : ℕ) : ℝ :=
  1 + b * n + b ^ 3 * (n.choose 2 : ℝ)

theorem layerExpectation_affine (b a d c : ℝ) :
    layerExpectation b (fun s => a * (s.1 : ℝ) + d * (s.2 : ℝ) + c) =
      fun s => a * (s.1 : ℝ) + (a * b ^ 2 + d) * (s.2 : ℝ) + ((a + d) * b + c) := by
  funext s
  have h0 : (fun x : ℕ => a * ((s.1 + x : ℕ) : ℝ) + d * (s.2 : ℝ) + c) =
      (fun x : ℕ => a * (x : ℝ) + (a * (s.1 : ℝ) + d * (s.2 : ℝ) + c)) := by
    funext x
    push_cast
    ring
  have h1 : (fun x : ℕ => a * ((s.1 + 1 + x : ℕ) : ℝ) + d * ((s.2 + 1 : ℕ) : ℝ) + c) =
      (fun x : ℕ => a * (x : ℝ) + (a * (s.1 : ℝ) + d * (s.2 : ℝ) + a + d + c)) := by
    funext x
    push_cast
    ring
  simp only [layerExpectation, h0, h1, FiniteCoins.binomialExpectation_affine]
  ring

theorem graphExpectation_affine (b a d c : ℝ) (n : ℕ) :
    graphExpectation b n (fun s => a * (s.1 : ℝ) + d * (s.2 : ℝ) + c) =
      a * phaseMean b n + d * (b * n) + c := by
  induction n generalizing a d c with
  | zero => simp [graphExpectation, phaseMean]
  | succ n ih =>
    rw [graphExpectation, layerExpectation_affine, ih]
    have hc : ((n + 1).choose 2 : ℝ) = (n : ℝ) + (n.choose 2 : ℝ) := by
      rw [Nat.choose_succ_succ]
      simp
    simp only [phaseMean, hc, Nat.cast_add, Nat.cast_one]
    ring

theorem explicitGraphExpectation_affine (b a d c : ℝ) (n : ℕ) :
    explicitGraphExpectation b n (fun s => a * (s.1 : ℝ) + d * (s.2 : ℝ) + c) =
      a * phaseMean b n + d * (b * n) + c := by
  rw [explicitGraphExpectation_eq, graphExpectation_affine]

theorem explicitGraphExpectation_mean (b : ℝ) (n : ℕ) :
    explicitGraphExpectation b n (fun s => (s.1 : ℝ)) = phaseMean b n := by
  simpa using explicitGraphExpectation_affine b 1 0 0 n

end
end SPLP.Window.GraphComparison

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Sum of the phase means at sizes n+1,...,n+q. The differences
of binomial coefficients make the phase induction telescope. -/
def graphBlockMean (b : ℝ) (q n : ℕ) : ℝ :=
  q + b * (((n + q).choose 2 : ℝ) - (n.choose 2 : ℝ)) +
    b ^ 3 * (((n + q).choose 3 : ℝ) - (n.choose 3 : ℝ))

theorem graphBlockMean_zero (b : ℝ) (n : ℕ) : graphBlockMean b 0 n = 0 := by
  simp [graphBlockMean]

theorem graphBlockMean_succ (b : ℝ) (q n : ℕ) :
    graphBlockMean b (q + 1) n = GraphComparison.phaseMean b n + graphBlockMean b q (n + 1) := by
  have h2 : ((n + 1).choose 2 : ℝ) = (n : ℝ) + (n.choose 2 : ℝ) := by
    rw [Nat.choose_succ_succ]
    simp
  have h3 : ((n + 1).choose 3 : ℝ) = (n.choose 2 : ℝ) + (n.choose 3 : ℝ) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
  have hn : n + 1 + q = n + (q + 1) := by omega
  simp only [graphBlockMean, GraphComparison.phaseMean, hn, h2, h3, Nat.cast_add, Nat.cast_one]
  ring

theorem graphPhasesExpectation_affine (b a c : ℝ) (q n : ℕ) :
    graphPhasesExpectation b q n (fun x => a * (x : ℝ) + c) = a * graphBlockMean b q n + c := by
  induction q generalizing n c with
  | zero => simp [graphPhasesExpectation, graphBlockMean_zero]
  | succ q ih =>
    have h (s : ℕ × ℕ) : (fun rest : ℕ => a * ((s.1 + rest : ℕ) : ℝ) + c) =
        (fun rest : ℕ => a * (rest : ℝ) + (a * (s.1 : ℝ) + c)) := by
      funext rest
      push_cast
      ring
    simp only [graphPhasesExpectation, h, ih]
    have hf : (fun s : ℕ × ℕ => a * graphBlockMean b q (n + 1) + (a * (s.1 : ℝ) + c)) =
        (fun s : ℕ × ℕ => a * (s.1 : ℝ) + 0 * (s.2 : ℝ) + (a * graphBlockMean b q (n + 1) + c)) := by
      funext s
      ring
    rw [hf, GraphComparison.explicitGraphExpectation_affine, graphBlockMean_succ]
    ring

/-- The printed cubic mean of the independent graph comparison,
including the initial insertion. The parameter q denotes k-1 phases. -/
theorem initial_graphPhases_mean (b : ℝ) (q : ℕ) :
    graphPhasesExpectation b q 0 (fun rest => ((1 + rest : ℕ) : ℝ)) =
      (q + 1 : ℕ) + b * (q.choose 2 : ℝ) + b ^ 3 * (q.choose 3 : ℝ) := by
  have h : (fun rest : ℕ => ((1 + rest : ℕ) : ℝ)) = (fun rest : ℕ => 1 * (rest : ℝ) + 1) := by
    funext rest
    push_cast
    ring
  rw [h, graphPhasesExpectation_affine]
  simp only [graphBlockMean, Nat.zero_add, Nat.choose_zero_succ, Nat.cast_zero,
    sub_zero, one_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Cubic expectation lower bound for recursive fresh phase sampling.
Literal Wolfe realization remains a separate obligation. -/
theorem initial_freshPhases_mean_lower {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (q : ℕ) :
    (q + 1 : ℕ) + b * (q.choose 2 : ℝ) + b ^ 3 * (q.choose 3 : ℝ) ≤
      freshPhasesExpectation b q 0 Rows.empty.grow (fun rest => ((1 + rest : ℕ) : ℝ)) := by
  rw [← initial_graphPhases_mean]
  exact initial_freshPhases_graph_expectation hb hb1 q (fun x => (x : ℝ))
    (fun _ _ h => Nat.cast_le.mpr h)

end
end SPLP.Window.Fresh
