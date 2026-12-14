/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarBase

namespace SPLP.Star
noncomputable section
open Counter

theorem marginal_center (c : ℝ) (b : ℕ) (S : Finset (Option (Fin (b + 1)))) (hn : none ∉ S) :
    setFunction c b (insert none S) - setFunction c b S =
      ∑ j, if some j ∈ S then -(c ^ (j.val + 1)) else 1 := by
  unfold setFunction
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : some j ∈ S <;> simp [edgeValue, hn, hj]

theorem marginal_leaf (c : ℝ) (b : ℕ) (S : Finset (Option (Fin (b + 1)))) (j : Fin (b + 1))
    (hj : some j ∉ S) : setFunction c b (insert (some j) S) - setFunction c b S =
      if none ∈ S then -1 else c ^ (j.val + 1) := by
  unfold setFunction
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · by_cases hn : none ∈ S <;> simp [edgeValue, hn, hj]
  · intro k _ hk
    simp [edgeValue, hk]
  · simp

/-- The actual marginal-chain vertex, for every total order on the star. -/
theorem greedy_eq_embedding (c : ℝ) (b : ℕ) (rank : Option (Fin (b + 1)) → ℕ)
    (hrank : Function.Injective rank) :
    greedyVertex (setFunction c b) rank = embedding
      (WithLp.toLp 2 (fun j => if rank (some j) < rank none then -(c ^ (j.val + 1)) else 1)) := by
  ext i
  cases i with
  | none =>
    change setFunction c b (insert none (orderPrefix rank none)) - setFunction c b (orderPrefix rank none) = _
    rw [marginal_center c b _ (by simp [orderPrefix])]
    simp [orderPrefix, total]
  | some j =>
    have hne : rank none ≠ rank (some j) := by
      intro h
      have := hrank h
      contradiction
    change setFunction c b (insert (some j) (orderPrefix rank (some j))) -
      setFunction c b (orderPrefix rank (some j)) = _
    rw [marginal_leaf c b _ j (by simp [orderPrefix])]
    simp only [orderPrefix, Finset.mem_filter, Finset.mem_univ, true_and, embedding_some]
    change (if rank none < rank (some j) then -1 else c ^ (j.val + 1)) =
      -(if rank (some j) < rank none then -(c ^ (j.val + 1)) else 1)
    split_ifs <;> first | omega | ring

theorem greedy_start (c : ℝ) (b : ℕ) (rank : Option (Fin (b + 1)) → ℕ)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    greedyVertex (setFunction c b) rank = embedding (vertex (widths c b) ∅) := by
  rw [greedy_eq_embedding c b rank hrank]
  apply congrArg embedding
  ext j
  simp [vertex, not_lt_of_gt (hfirst j)]

theorem greedy_eq_oracle (c : ℝ) (b : ℕ) (y : Space (Fin (b + 1)))
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hrank : Function.Injective rank) (hsort : Block.SortedBy y tie rank)
    (htie : ∀ j, tie (some j) < tie none) :
    greedyVertex (setFunction c b) rank = oracle c b y := by
  rw [greedy_eq_embedding c b rank hrank]
  apply congrArg embedding
  ext j
  have hj : rank (some j) < rank none ↔ y (some j) ≤ y none := by
    rw [hsort]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h.le
      · exact h.le
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, htie j⟩
  change (if rank (some j) < rank none then -(c ^ (j.val + 1)) else 1) =
    1 - (if j ∈ Finset.univ.filter (fun r => y (some r) ≤ y none) then widths c b j else 0)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, widths, width]
  split_ifs <;> ring

def orderOracle (c : ℝ) (b : ℕ) (tie : Option (Fin (b + 1)) → ℕ)
    (y : Space (Fin (b + 1))) : Space (Fin (b + 1)) :=
  greedyVertex (setFunction c b) (Block.sortedRank y tie)

theorem orderOracle_eq (c : ℝ) (b : ℕ) (tie : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none) :
    orderOracle c b tie = oracle c b := by
  funext y
  exact greedy_eq_oracle c b y tie _ (Block.sortedRank_injective y tie hinj)
    (Block.sortedRank_sorted y tie hinj) htie

def price (b : ℕ) (y : Space (Fin (b + 1))) : EuclideanSpace ℝ (Fin (b + 1)) :=
  WithLp.toLp 2 (fun j => y none - y (some j))

theorem inner_embedding_price (b : ℕ) (x : EuclideanSpace ℝ (Fin (b + 1))) (y : Space (Fin (b + 1))) :
    inner ℝ (embedding x) y = inner ℝ x (price b y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option,
    embedding_none, embedding_some, total, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change y none * x j + y (some j) * -x j = (y none - y (some j)) * x j
  ring

theorem oracle_eq_price (c : ℝ) (b : ℕ) (y : Space (Fin (b + 1))) :
    oracle c b y = embedding (boxOracle c b (price b y)) := by
  apply congrArg embedding
  apply congrArg (vertex (widths c b))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change y (some j) ≤ y none ↔ 0 ≤ y none - y (some j)
  exact sub_nonneg.symm

/-- Linear optimality on the literal base polytope, for every ambient price. -/
theorem orderOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (tie : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none) (y : Space (Fin (b + 1))) :
    orderOracle c b tie y ∈ basePolytope (setFunction c b) ∧
    ∀ z ∈ basePolytope (setFunction c b), inner ℝ (orderOracle c b tie y) y ≤ inner ℝ z y := by
  rw [orderOracle_eq c b tie hinj htie, basePolytope_eq_box_image, oracle_eq_price]
  obtain ⟨hm, hmin⟩ := boxOracle_minimizes hc b (price b y)
  refine ⟨Set.mem_image_of_mem _ hm, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  rw [inner_embedding_price, inner_embedding_price]
  exact hmin x hx

end
end SPLP.Star
