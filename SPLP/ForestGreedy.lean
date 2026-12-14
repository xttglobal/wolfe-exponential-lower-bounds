/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestBase
import SPLP.GreedyOrder

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def greedyCoefficients (F : OrientedGraph α ι) (A B : ι → ℝ) (rank : α → ℕ) : ι → ℝ :=
  fun j => if rank (F.tail j) < rank (F.head j) then A j else -B j

omit [Fintype ι] in
theorem edge_greedy_marginal (F : OrientedGraph α ι) (A B : ι → ℝ)
    (rank : α → ℕ) (hrank : Function.Injective rank) (v : α) (j : ι) :
    edgeValue F A B (insert v (orderPrefix rank v)) j - edgeValue F A B (orderPrefix rank v) j =
      greedyCoefficients F A B rank j * generator F j v := by
  have hne := (F.adjacent j).ne
  have hrne : rank (F.tail j) ≠ rank (F.head j) := fun h => hne (hrank h)
  by_cases ht : v = F.tail j
  · subst v
    rcases lt_or_gt_of_ne hrne with h | h
    · simp [edgeValue, orderPrefix, greedyCoefficients, generator, hne, hne.symm, h, h.not_gt]
    · simp [edgeValue, orderPrefix, greedyCoefficients, generator, hne, hne.symm, h, h.not_gt]
  · by_cases hh : v = F.head j
    · subst v
      rcases lt_or_gt_of_ne hrne with h | h
      · simp [edgeValue, orderPrefix, greedyCoefficients, generator, hne, hne.symm, h]
      · simp [edgeValue, orderPrefix, greedyCoefficients, generator, hne, hne.symm, h.not_gt]
    · simp [edgeValue, generator, ht, hh, Ne.symm ht, Ne.symm hh]

/-- Greedy marginal chains choose endpoints edge by edge, even when many
edges meet. No disjoint-pair assumption is used. -/
theorem greedy_eq_embed (F : OrientedGraph α ι) (A B : ι → ℝ)
    (rank : α → ℕ) (hrank : Function.Injective rank) :
    greedyVertex (setFunction F A B) rank = embed F (greedyCoefficients F A B rank) := by
  ext v
  change (∑ j, edgeValue F A B (insert v (orderPrefix rank v)) j) -
    (∑ j, edgeValue F A B (orderPrefix rank v) j) = (∑ j, greedyCoefficients F A B rank j • generator F j) v
  rw [← Finset.sum_sub_distrib]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => edge_greedy_marginal F A B rank hrank v j)

omit [Fintype α] [Fintype ι] [DecidableEq α] in
theorem greedyCoefficients_mem_box (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hAB : ∀ j, 0 ≤ A j + B j) (rank : α → ℕ) :
    greedyCoefficients F A B rank ∈ coordinateBox A B := by
  intro j
  have h := hAB j
  unfold greedyCoefficients
  split_ifs <;> constructor <;> linarith

theorem greedy_mem_basePolytope (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hAB : ∀ j, 0 ≤ A j + B j) (rank : α → ℕ) (hrank : Function.Injective rank) :
    greedyVertex (setFunction F A B) rank ∈ basePolytope (setFunction F A B) := by
  rw [greedy_eq_embed F A B rank hrank]
  exact embed_mem_basePolytope F A B (greedyCoefficients_mem_box F A B hAB rank)

theorem inner_embed (F : OrientedGraph α ι) (s : ι → ℝ) (y : EuclideanSpace ℝ α) :
    inner ℝ (embed F s) y = ∑ j, s j * (y (F.tail j) - y (F.head j)) := by
  change inner ℝ (∑ j, s j • generator F j) y = _
  simp only [sum_inner, real_inner_smul_left, inner_generator]

omit [Fintype α] [Fintype ι] [DecidableEq α] in
/-- Exact endpoint decisions of a sorted greedy order, including its tie
rule. Arbitrary total-order rankings are allowed. -/
theorem sorted_edge_choice (F : OrientedGraph α ι) (A B : ι → ℝ)
    (y : EuclideanSpace ℝ α) (tie rank : α → ℕ) (hsort : Block.SortedBy y tie rank) (j : ι) :
    greedyCoefficients F A B rank j =
      if y (F.tail j) < y (F.head j) ∨
          (y (F.tail j) = y (F.head j) ∧ tie (F.tail j) < tie (F.head j))
      then A j else -B j := by
  simp only [greedyCoefficients, hsort (F.tail j) (F.head j)]

theorem sorted_greedy_minimizes (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j)
    (y : EuclideanSpace ℝ α) (tie rank : α → ℕ)
    (hrank : Function.Injective rank) (hsort : Block.SortedBy y tie rank) :
    greedyVertex (setFunction F A B) rank ∈ basePolytope (setFunction F A B) ∧
      ∀ x ∈ basePolytope (setFunction F A B),
        inner ℝ (greedyVertex (setFunction F A B) rank) y ≤ inner ℝ x y := by
  refine ⟨greedy_mem_basePolytope F A B hAB rank hrank, ?_⟩
  intro x hx
  rw [basePolytope_eq_image F hF] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [greedy_eq_embed F A B rank hrank, inner_embed, inner_embed]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hl, hu⟩ := hs j
  rw [sorted_edge_choice F A B y tie rank hsort j]
  split_ifs with h
  · have hneg : y (F.tail j) - y (F.head j) ≤ 0 := by
      rcases h with h | ⟨h, _⟩ <;> linarith
    exact mul_le_mul_of_nonpos_right hu hneg
  · have hpos : 0 ≤ y (F.tail j) - y (F.head j) := by
      have hh : ¬ y (F.tail j) < y (F.head j) := fun hh => h (Or.inl hh)
      linarith
    exact mul_le_mul_of_nonneg_right hl hpos

def orderOracle (F : OrientedGraph α ι) (A B : ι → ℝ) (tie : α → ℕ)
    (y : EuclideanSpace ℝ α) : EuclideanSpace ℝ α :=
  greedyVertex (setFunction F A B) (Block.sortedRank y tie)

theorem orderOracle_minimizes (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j) (tie : α → ℕ)
    (htie : Function.Injective tie) (y : EuclideanSpace ℝ α) :
    orderOracle F A B tie y ∈ basePolytope (setFunction F A B) ∧
      ∀ x ∈ basePolytope (setFunction F A B), inner ℝ (orderOracle F A B tie y) y ≤ inner ℝ x y :=
  sorted_greedy_minimizes F hF A B hAB y tie _
    (Block.sortedRank_injective y tie htie) (Block.sortedRank_sorted y tie htie)

end
end SPLP.Forest
