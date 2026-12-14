/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBinomialExpectation

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def selectedCount {n : ℕ} (sources edges : Fin n → Bool) : ℕ :=
  ∑ i, (sources i).toNat * (edges i).toNat

theorem selectedCount_cons {n : ℕ} (sources : Fin (n + 1) → Bool) (B : Bool)
    (edges : Fin n → Bool) :
    selectedCount sources (consBit B edges) = (sources 0).toNat * B.toNat +
      selectedCount (fun i => sources i.succ) edges := by
  simp only [selectedCount, Fin.sum_univ_succ, consBit, Fin.cases_zero, Fin.cases_succ]

theorem wordCount_split {n : ℕ} (sources : Fin (n + 1) → Bool) :
    wordCount sources = (sources 0).toNat + wordCount (fun i => sources i.succ) := by
  simp only [wordCount, Fin.sum_univ_succ]

/-- For each fixed source word, its selected independent edges have
exactly Bin(number of selected sources,p) law, for every observable. -/
theorem selectedCount_expectation (p : ℝ) (n : ℕ) (sources : Fin n → Bool) (f : ℕ → ℝ) :
    expectation p (fun edges => f (selectedCount sources edges)) =
      binomialExpectation p (wordCount sources) f := by
  induction n generalizing f with
  | zero => simp [selectedCount, wordCount, expectation_const, binomialExpectation_zero]
  | succ n ih =>
    rw [expectation_consBit]
    simp only [selectedCount_cons, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add]
    rw [wordCount_split]
    cases hs : sources 0 with
    | false =>
      simp only [Bool.toNat_false, zero_add, ih]
      ring
    | true =>
      simp only [Bool.toNat_true, ih, Nat.add_comm 1]
      rw [binomialExpectation_succ]
      rw [ih _ (fun x => f (x + 1))]

end
end SPLP.FiniteCoins
