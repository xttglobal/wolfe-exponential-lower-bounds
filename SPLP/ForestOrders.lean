/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestGreedy

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- A potential with a prescribed price on each forest edge. The separating
cuts provide a right inverse to the edge-difference map. -/
def dualPotential (F : OrientedGraph α ι) (q : ι → ℝ) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun v => ∑ j, if v ∈ cut F j then q j else 0)

theorem dualPotential_edge (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (q : ι → ℝ) (i : ι) :
    dualPotential F q (F.tail i) - dualPotential F q (F.head i) = q i := by
  change (∑ j, if F.tail i ∈ cut F j then q j else 0) -
    (∑ j, if F.head i ∈ cut F j then q j else 0) = q i
  rw [← Finset.sum_sub_distrib]
  have hterm (j : ι) :
      (if F.tail i ∈ cut F j then q j else 0) - (if F.head i ∈ cut F j then q j else 0) =
        q j * (if i = j then 1 else 0) := by
    rw [← generator_cut_sum F hF i j, generator_subset_sum]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Every orientation of a forest extends to a total order. This derives
the order from an explicit potential, avoiding an assumed topological order. -/
theorem exists_order_with_edges (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (S : Finset ι) :
    ∃ rank : α → ℕ, Function.Injective rank ∧
      ∀ j, (rank (F.tail j) < rank (F.head j) ↔ j ∈ S) := by
  let q : ι → ℝ := fun j => if j ∈ S then -1 else 1
  let y := dualPotential F q
  let tie : α → ℕ := fun v => (Fintype.equivFin α v).val
  have htie : Function.Injective tie := Fin.val_injective.comp (Fintype.equivFin α).injective
  refine ⟨Block.sortedRank y tie, Block.sortedRank_injective y tie htie, ?_⟩
  intro j
  rw [Block.sortedRank_sorted y tie htie (F.tail j) (F.head j)]
  have h := dualPotential_edge F hF q j
  change y (F.tail j) - y (F.head j) = q j at h
  by_cases hj : j ∈ S
  · have hq : q j = -1 := if_pos hj
    rw [hq] at h
    simp only [hj, iff_true]
    exact Or.inl (by linarith)
  · have hq : q j = 1 := if_neg hj
    rw [hq] at h
    simp only [hj, iff_false, not_or, not_and]
    constructor
    · linarith
    · intro heq
      linarith

theorem exists_starting_order (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) :
    ∃ rank : α → ℕ, Function.Injective rank ∧ ∀ j, rank (F.tail j) < rank (F.head j) := by
  obtain ⟨rank, hinj, h⟩ := exists_order_with_edges F hF Finset.univ
  exact ⟨rank, hinj, fun j => (h j).mpr (Finset.mem_univ _)⟩

theorem exists_lower_tie_order (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) :
    ∃ rank : α → ℕ, Function.Injective rank ∧ ∀ j, rank (F.head j) < rank (F.tail j) := by
  obtain ⟨rank, hinj, h⟩ := exists_order_with_edges F hF ∅
  refine ⟨rank, hinj, ?_⟩
  intro j
  have hn : ¬rank (F.tail j) < rank (F.head j) := by simpa using h j
  have hne : rank (F.tail j) ≠ rank (F.head j) := fun heq => (F.adjacent j).ne (hinj heq)
  omega

end
end SPLP.Forest
