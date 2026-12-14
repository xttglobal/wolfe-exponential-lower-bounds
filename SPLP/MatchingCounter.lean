/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTransfer
import SPLP.BlockGeometry

/-! Explicit matching-coordinate oracle and counter run. Identification of
the embedded box with the submodular base polytope is a separate theorem;
the point map, oracle tie rule, and complete Wolfe execution are concrete here. -/

namespace SPLP.Matching
noncomputable section
open Counter

abbrev Space (b : ℕ) := EuclideanSpace ℝ (Fin (b + 1) ⊕ Fin (b + 1))

def pointMap (b : ℕ) : EuclideanSpace ℝ (Fin (b + 1)) →ᵃ[ℝ] Space b := Block.embedding 0

/-- The pair oracle compares the two ground-set prices, resolving equality
by placing `b_j` before `a_j` and therefore selecting the lower endpoint. -/
def oracle (c : ℝ) (b : ℕ) (y : Space b) : Space b :=
  pointMap b (vertex (widths c b) (Finset.univ.filter fun j => y (.inr j) ≤ y (.inl j)))

theorem oracle_pointMap (c : ℝ) (b : ℕ) (x : EuclideanSpace ℝ (Fin (b + 1))) :
    oracle c b (pointMap b x) = pointMap b (boxOracle c b x) := by
  apply congrArg (pointMap b)
  apply congrArg (vertex (widths c b))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pointMap,
    Block.embedding_inl, Block.embedding_inr, Pi.zero_apply, zero_div, add_zero]
  constructor <;> intro h <;> linarith

@[simp] theorem pointMap_zero (b : ℕ) : pointMap b 0 = 0 := by
  ext i
  cases i <;> simp [pointMap]

/-- The linear objective in block coordinates uses the difference of the
prices at the two ground-set elements. -/
def price (b : ℕ) (y : Space b) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.toLp 2 (fun j => y (.inl j) - y (.inr j))

theorem inner_pointMap (b : ℕ) (x : EuclideanSpace ℝ (Fin (b + 1))) (y : Space b) :
    inner ℝ (pointMap b x) y = inner ℝ x (price b y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    pointMap, Block.embedding_inl, Block.embedding_inr, Pi.zero_apply, zero_div, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change y (.inl j) * x j + y (.inr j) * -x j = (y (.inl j) - y (.inr j)) * x j
  ring

theorem oracle_eq_price (c : ℝ) (b : ℕ) (y : Space b) :
    oracle c b y = pointMap b (boxOracle c b (price b y)) := by
  apply congrArg (pointMap b)
  apply congrArg (vertex (widths c b))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change y (.inr j) ≤ y (.inl j) ↔ 0 ≤ y (.inl j) - y (.inr j)
  exact sub_nonneg.symm

/-- Genuine linear optimization over the entire embedded box, for every
ambient objective vector, not only the iterates in the matching subspace. -/
theorem oracle_minimizes {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (y : Space b) :
    oracle c b y ∈ pointMap b '' box c b ∧
    ∀ z ∈ pointMap b '' box c b, inner ℝ (oracle c b y) y ≤ inner ℝ z y := by
  obtain ⟨hm, hmin⟩ := boxOracle_minimizes hc b (price b y)
  rw [oracle_eq_price]
  refine ⟨Set.mem_image_of_mem _ hm, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  rw [inner_pointMap, inner_pointMap]
  exact hmin x hx

/-- Actual matching-coordinate runs have the exact exponential duration.
No count or reference-trajectory agreement is built into `WolfeRun`. -/
theorem wolfe_exact {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    Nonempty (WolfeRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = pointMap b (closedPoint c b m) ∧
        run.corral m = pointMap b '' corralSet c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧ run.point N = 0 := by
  have h := transferred_wolfe_exact hc b (Block.transfer (0 : Fin (b + 1) → ℝ))
    (oracle := oracle c b) (oracle_pointMap c b)
  have hz : Block.embedding (0 : Fin (b + 1) → ℝ) 0 = 0 := pointMap_zero b
  simpa only [Block.transfer, pointMap, hz] using h

/-- The oracle outputs the embedded box vertices in the same binary order. -/
theorem wolfe_entering {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (run : WolfeRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) N)
    {t : ℕ} (ht : t < N) :
    oracle c b (run.point t) = pointMap b (vertex (widths c b) (entering b t)) := by
  obtain ⟨hN, hp, _, _⟩ := (wolfe_exact hc b).2 N run
  rw [(hp t ht.le).1, oracle_pointMap, closedPoint_oracle hc (by omega)]

end
end SPLP.Matching
