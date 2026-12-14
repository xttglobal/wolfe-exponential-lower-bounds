/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingCounter
import SPLP.GreedyOrder

/-! The specified direct-sum submodular function and every permitted
order-based greedy oracle, identified with the concrete matching counter. -/

namespace SPLP.Matching
noncomputable section
open Counter

def setFunction (c : ℝ) (b : ℕ) : Finset (Fin (b + 1) ⊕ Fin (b + 1)) → ℝ :=
  Block.setFunction 1 (fun j => c ^ (j.val + 1)) 0

@[simp] theorem setFunction_empty (c : ℝ) (b : ℕ) : setFunction c b ∅ = 0 := by
  simp [setFunction]

@[simp] theorem setFunction_univ (c : ℝ) (b : ℕ) : setFunction c b Finset.univ = 0 := by
  simp [setFunction]

theorem setFunction_submodular {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (S T : Finset (Fin (b + 1) ⊕ Fin (b + 1))) :
    setFunction c b (S ∪ T) + setFunction c b (S ∩ T) ≤ setFunction c b S + setFunction c b T := by
  apply Block.setFunction_submodular
  intro j
  have hp := pow_nonneg hc (j.val + 1)
  change 0 ≤ 1 + c ^ (j.val + 1)
  linarith

theorem setFunction_nonneg {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (S : Finset (Fin (b + 1) ⊕ Fin (b + 1))) : 0 ≤ setFunction c b S := by
  unfold setFunction Block.setFunction
  apply Finset.sum_nonneg
  intro j _
  dsimp [Block.value]
  split_ifs <;> positivity

/-- Equality with the subset-inequality base polytope, not a definition by image. -/
theorem basePolytope_eq_box_image (c : ℝ) (b : ℕ) :
    basePolytope (setFunction c b) = pointMap b '' box c b := by
  rw [setFunction, Block.basePolytope_eq_image]
  change Block.embedding 0 '' Block.coordinateBox 1 (fun j : Fin (b + 1) => c ^ (j.val + 1)) 0 =
    Block.embedding 0 '' box c b
  congr 1
  ext s
  apply forall_congr'
  intro j
  simp [widths, width]

theorem zero_mem_basePolytope {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (0 : Space b) ∈ basePolytope (setFunction c b) := by
  constructor
  · simp
  · intro S
    simpa using setFunction_nonneg hc b S

/-- Literal greedy marginals agree with the pair oracle for every permitted
fixed order and every sorting of the objective according to that order. -/
theorem greedy_eq_oracle (c : ℝ) (b : ℕ) (y : Space b)
    (tie rank : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hrank : Function.Injective rank) (hsort : Block.SortedBy y tie rank)
    (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    greedyVertex (setFunction c b) rank = oracle c b y := by
  rw [setFunction, Block.greedy_eq_embedding _ _ _ rank hrank]
  apply congrArg (Block.embedding 0)
  ext j
  have hj := Block.sorted_pair_lower hsort j (htie j)
  change (if rank (.inr j) < rank (.inl j) then 0 / 2 - c ^ (j.val + 1) else 1 - 0 / 2) =
    1 - (if j ∈ Finset.univ.filter (fun r => y (.inr r) ≤ y (.inl r)) then widths c b j else 0)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, widths, width]
  split_ifs <;> ring

/-- Actual order-based greedy oracle, defined from its sorted marginal chain. -/
def orderOracle (c : ℝ) (b : ℕ) (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (y : Space b) : Space b :=
  greedyVertex (setFunction c b) (Block.sortedRank y tie)

theorem orderOracle_eq (c : ℝ) (b : ℕ) (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    orderOracle c b tie = oracle c b := by
  funext y
  exact greedy_eq_oracle c b y tie _ (Block.sortedRank_injective y tie hinj)
    (Block.sortedRank_sorted y tie hinj) htie

/-- The specified greedy oracle optimizes over the actual base polytope. -/
theorem orderOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) (y : Space b) :
    orderOracle c b tie y ∈ basePolytope (setFunction c b) ∧
    ∀ z ∈ basePolytope (setFunction c b), inner ℝ (orderOracle c b tie y) y ≤ inner ℝ z y := by
  rw [orderOracle_eq c b tie hinj htie, basePolytope_eq_box_image]
  exact oracle_minimizes hc b y

/-- Exact exponential duration on the stated submodular base polytope with
any fixed order satisfying `b_j ≺ a_j`. -/
theorem orderBased_wolfe_exact {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    Nonempty (WolfeRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = pointMap b (closedPoint c b m) ∧
        run.corral m = pointMap b '' corralSet c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧ run.point N = 0 := by
  rw [orderOracle_eq c b tie hinj htie]
  exact wolfe_exact hc b

end
end SPLP.Matching
