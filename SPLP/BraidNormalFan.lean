/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexBaseFunctions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-! A geometric interface for the braid-fan characterization of generalized
permutohedra (Postnikov--Reiner--Williams, Proposition 3.2). Normal cones
use minimization; this reverses every cone simultaneously and leaves the
braid fan unchanged. No submodular function occurs in the definitions. -/
namespace SPLP.Braid
noncomputable section
open scoped Classical
open Submodular
variable {α : Type} [Fintype α] [DecidableEq α]

def chamber (rank : α → ℕ) : Set (EuclideanSpace ℝ α) :=
  {y | ∀ i j, rank i < rank j → y i ≤ y j}

def normalCone (P : Set (EuclideanSpace ℝ α)) (v : EuclideanSpace ℝ α) :
    Set (EuclideanSpace ℝ α) :=
  {y | ∀ x ∈ P, inner ℝ v y ≤ inner ℝ x y}

/-- Every closed braid chamber lies in a normal cone of the set. -/
def Compatible (P : Set (EuclideanSpace ℝ α)) : Prop :=
  ∀ rank : α → ℕ, Function.Injective rank →
    ∃ v ∈ P, chamber rank ⊆ normalCone P v

/-- The normal-fan characterization, with the nonempty-polytope condition
expressed as a finite convex hull, including lower-dimensional polytopes. -/
def IsGeneralizedPermutohedron (P : Set (EuclideanSpace ℝ α)) : Prop :=
  (∃ V : Finset (EuclideanSpace ℝ α), V.Nonempty ∧ P = convexHull ℝ (V : Set _)) ∧
    Compatible P

omit [DecidableEq α] in
theorem exists_sorted_rank (y : EuclideanSpace ℝ α) :
    ∃ rank : α → ℕ, Function.Injective rank ∧ y ∈ chamber rank := by
  let tie : α → ℕ := fun i => (Fintype.equivFin α i).val
  have htie : Function.Injective tie := Fin.val_injective.comp (Fintype.equivFin α).injective
  refine ⟨Block.sortedRank y tie, Block.sortedRank_injective y tie htie, ?_⟩
  intro i j hij
  exact ((Block.sortedRank_sorted y tie htie i j).mp hij).elim
    (fun h => h.le) (fun h => h.1.le)

theorem compatible_nonempty {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P) :
    P.Nonempty := by
  obtain ⟨rank, hrank, _⟩ := exists_sorted_rank (0 : EuclideanSpace ℝ α)
  obtain ⟨v, hv, _⟩ := hP rank hrank
  exact ⟨v, hv⟩

theorem base_compatible {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    Compatible (basePolytope f) := by
  intro rank hrank
  refine ⟨greedyVertex f rank, greedy_mem_base hf h0 hrank, ?_⟩
  intro y hy
  exact (greedy_minimizes hf h0 hrank y hy).2

/-- A negative subset indicator turns minimization into maximization
of the corresponding subset sum. -/
def negativeIndicator (S : Finset α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun i => if i ∈ S then (-1 : ℝ) else 0)

theorem inner_negativeIndicator (x : EuclideanSpace ℝ α) (S : Finset α) :
    inner ℝ x (negativeIndicator S) = -subsetSum S x := by
  simp [negativeIndicator, subsetSum, PiLp.inner_apply, RCLike.inner_apply,
    Finset.sum_neg_distrib]

theorem indicator_cut_mem (rank : α → ℕ) (n : ℕ) :
    negativeIndicator (cut rank n) ∈ chamber rank := by
  intro i j hij
  change (if i ∈ cut rank n then (-1 : ℝ) else 0) ≤
    if j ∈ cut rank n then -1 else 0
  by_cases hi : rank i < n <;> by_cases hj : rank j < n <;>
    simp only [mem_cut, hi, hj, if_true, if_false] <;> norm_num <;> omega

/-- Strict separation, specialized once to the Euclidean objective
orientation used throughout the greedy proof. -/
theorem exists_separating_objective {P : Set (EuclideanSpace ℝ α)}
    (hconv : Convex ℝ P) (hclosed : IsClosed P) {x : EuclideanSpace ℝ α} (hx : x ∉ P) :
    ∃ y : EuclideanSpace ℝ α, ∀ v ∈ P, inner ℝ x y < inner ℝ v y := by
  obtain ⟨L, t, hxt, htv⟩ := geometric_hahn_banach_point_closed hconv hclosed hx
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ α)).symm L, ?_⟩
  intro v hv
  rw [real_inner_comm _ x, real_inner_comm _ v, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]
  exact hxt.trans (htv v hv)

end
end SPLP.Braid
