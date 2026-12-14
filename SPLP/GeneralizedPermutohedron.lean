/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BraidBaseRecovery

/-! Both directions of the geometric braid-normal-fan characterization.
Finite generation of a base is proved by separation and greedy optimality;
it is not assumed as part of the input submodular function. -/
namespace SPLP.Braid
noncomputable section
open scoped Classical
open Submodular
variable {α : Type} [Fintype α] [DecidableEq α]

/-- A finite carrier for all coordinate orders; unused slots avoid a
surjectivity proof for sorted ranks. -/
abbrev FiniteRank (α : Type) [Fintype α] := α ↪ Fin (Fintype.card α + 1)

def rankOf (r : FiniteRank α) (i : α) : ℕ := (r i).val

theorem rankOf_injective (r : FiniteRank α) : Function.Injective (rankOf r) :=
  Fin.val_injective.comp r.injective

theorem exists_sorted_finite_rank (y : EuclideanSpace ℝ α) :
    ∃ r : FiniteRank α, y ∈ chamber (rankOf r) := by
  let tie : α → ℕ := fun i => (Fintype.equivFin α i).val
  have htie : Function.Injective tie := Fin.val_injective.comp (Fintype.equivFin α).injective
  have hbound (i : α) : Block.sortedRank y tie i < Fintype.card α + 1 := by
    have h := Finset.card_filter_le (Finset.univ : Finset α) (fun j => Block.keyBefore y tie j i)
    change (Finset.univ.filter (fun j => Block.keyBefore y tie j i)).card < Fintype.card α + 1
    simpa only [Finset.card_univ] using Nat.lt_succ_of_le h
  let r : FiniteRank α :=
    ⟨fun i => ⟨Block.sortedRank y tie i, hbound i⟩,
      fun i j h => Block.sortedRank_injective y tie htie (congrArg Fin.val h)⟩
  refine ⟨r, ?_⟩
  intro i j hij
  exact ((Block.sortedRank_sorted y tie htie i j).mp hij).elim
    (fun h => h.le) (fun h => h.1.le)

theorem base_greedy_hull {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    basePolytope f = convexHull ℝ
      (Set.range (fun r : FiniteRank α => greedyVertex f (rankOf r))) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    obtain ⟨y, hy⟩ := exists_separating_objective (convex_convexHull ℝ _)
      ((Set.finite_range _).isClosed_convexHull ℝ) hnot
    obtain ⟨r, hsort⟩ := exists_sorted_finite_rank y
    have hmem := subset_convexHull ℝ
      (Set.range (fun r : FiniteRank α => greedyVertex f (rankOf r))) (Set.mem_range_self r)
    have hmin := (greedy_minimizes hf h0 (rankOf_injective r) y hsort).2 x hx
    exact (not_lt_of_ge hmin) (hy _ hmem)
  · apply convexHull_min
    · rintro x ⟨r, rfl⟩
      exact greedy_mem_base hf h0 (rankOf_injective r)
    · exact basePolytope_convex f

theorem base_is_generalizedPermutohedron {f : Finset α → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    IsGeneralizedPermutohedron (basePolytope f) := by
  have hfin : (Set.range (fun r : FiniteRank α => greedyVertex f (rankOf r))).Finite :=
    Set.finite_range _
  refine ⟨⟨hfin.toFinset, ?_, ?_⟩, base_compatible hf h0⟩
  · obtain ⟨r, _⟩ := exists_sorted_finite_rank (0 : EuclideanSpace ℝ α)
    exact ⟨greedyVertex f (rankOf r), hfin.mem_toFinset.mpr (Set.mem_range_self r)⟩
  · simpa only [Set.Finite.coe_toFinset] using base_greedy_hull hf h0

/-- The equivalence uses an independent geometric definition: a nonempty
finite convex hull with a normal cone containing every braid chamber.
All functions and polytopes may have arbitrary real coefficients. -/
theorem generalizedPermutohedron_iff_base (P : Set (EuclideanSpace ℝ α)) :
    IsGeneralizedPermutohedron P ↔
      ∃ f : Finset α → ℝ, IsSubmodular f ∧ f ∅ = 0 ∧ P = basePolytope f := by
  constructor
  · intro hP
    obtain ⟨hf, h0, hbase⟩ := generalizedPermutohedron_is_base hP
    exact ⟨support P, hf, h0, hbase.symm⟩
  · rintro ⟨f, hf, h0, rfl⟩
    exact base_is_generalizedPermutohedron hf h0

end
end SPLP.Braid
