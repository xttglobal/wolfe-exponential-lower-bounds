/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissBounds

namespace SPLP.Bareiss
noncomputable section

/-- The exact finite set of cells whose arithmetic is executed at pivot k.
There are two multiplications, one subtraction and one exact division per cell. -/
def activeCells (n k : ℕ) : Finset (Fin n × Fin (n+1)) :=
  Finset.univ.filter (fun ij => k< ij.1.val ∧ k< ij.2.val)

def stepOperations (n k : ℕ) : ℕ := 4*(activeCells n k).card

def eliminationOperations (n : ℕ) : ℕ := ∑ k∈Finset.range n,stepOperations n k

theorem stepOperations_le (n k : ℕ) : stepOperations n k≤4*n*(n+1) := by
  have h : (activeCells n k).card≤n*(n+1) := by
    simpa only [activeCells,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin (n+1)))
        (fun ij => k< ij.1.val ∧ k< ij.2.val)
  exact (Nat.mul_le_mul_left 4 h).trans_eq (by ring)

/-- Cubic rational-operation count for the materialized finite-table loop.
Indexing, copies and comparisons are not rational arithmetic operations. -/
theorem eliminationOperations_le (n : ℕ) : eliminationOperations n≤4*n^2*(n+1) := by
  calc
    _ ≤ ∑ _k∈Finset.range n,4*n*(n+1) := Finset.sum_le_sum (fun k _ => stepOperations_le n k)
    _ = _ := by simp;ring

/-- Recomputing at most n+1 projections retains the claimed quartic
elimination contribution per major cycle. Back substitution is separate. -/
theorem cycleEliminationOperations_le (n : ℕ) :
    (n+1)*eliminationOperations n≤4*(n+1)^4 := by
  have h := Nat.mul_le_mul_left (n+1) (eliminationOperations_le n)
  calc
    _ ≤ (n+1)*(4*n^2*(n+1)) := h
    _ ≤ 4*(n+1)^4 := by nlinarith

end
end SPLP.Bareiss
