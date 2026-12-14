/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestVertices
import SPLP.StarBase
import SPLP.MatchingBase
import Mathlib.Combinatorics.SimpleGraph.Star

namespace SPLP.Forest
noncomputable section
open scoped Classical

def matchingGraph (ι : Type) : SimpleGraph (ι ⊕ ι) where
  Adj u v := match u, v with
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

def matching (ι : Type) : OrientedGraph (ι ⊕ ι) ι where
  graph := matchingGraph ι
  tail := Sum.inl
  head := Sum.inr
  adjacent := fun _ => rfl
  edge_injective := by intro i j h; simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_self, and_false, or_false] using h
  edge_complete := by
    intro u v h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact h.elim
      | inr j => cases h; exact ⟨i, rfl⟩
    | inr i =>
      cases v with
      | inl j => cases h; exact ⟨i, Sym2.eq_swap⟩
      | inr j => exact h.elim

theorem matching_acyclic (ι : Type) : (matching ι).graph.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  obtain ⟨j, hj⟩ := (matching ι).edge_complete u v h
  rw [← hj]
  apply SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (Sum.inl_ne_inr)
  ext v
  cases v <;> simp [SimpleGraph.neighborSet, SimpleGraph.deleteEdges_adj, matching, matchingGraph, eq_comm]

def star (ι : Type) : OrientedGraph (Option ι) ι where
  graph := SimpleGraph.starGraph none
  tail := fun _ => none
  head := some
  adjacent := by intro j; simp
  edge_injective := by
    intro i j h
    simpa [Sym2.eq_iff] using h
  edge_complete := by
    intro u v h
    rw [SimpleGraph.starGraph_adj] at h
    rcases h.2 with rfl | rfl
    · cases v with
      | none => exact (h.1 rfl).elim
      | some j => exact ⟨j, rfl⟩
    · cases u with
      | none => exact (h.1 rfl).elim
      | some j => exact ⟨j, Sym2.eq_swap⟩

theorem star_acyclic (ι : Type) : (star ι).graph.IsAcyclic := SimpleGraph.isAcyclic_starGraph none

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matching_setFunction (A B : ι → ℝ) :
    setFunction (matching ι) A B = Block.setFunction A B 0 := by
  funext S
  rfl

theorem matching_family (c : ℝ) (b : ℕ) :
    setFunction (matching (Fin (b + 1))) (fun _ => 1) (fun j => c ^ (j.val + 1)) =
      Matching.setFunction c b := rfl

theorem star_family (c : ℝ) (b : ℕ) :
    setFunction (star (Fin (b + 1))) (fun _ => 1) (fun j => c ^ (j.val + 1)) =
      Star.setFunction c b := rfl

theorem matching_embed (s : ι → ℝ) :
    embed (matching ι) s = Block.embedding 0 (WithLp.toLp 2 s) := by
  ext v
  cases v <;> simp [embed, generator, matching, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, Block.embedding_inl, Block.embedding_inr]

theorem star_embed (s : ι → ℝ) : embed (star ι) s = Star.embedding (WithLp.toLp 2 s) := by
  ext v
  cases v <;> simp [embed, generator, star, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, Star.embedding_none, Star.embedding_some, Star.total]

theorem matching_gram (i j : ι) :
    inner ℝ (generator (matching ι) i) (generator (matching ι) j) = if i = j then 2 else 0 := by
  rw [inner_generator]
  by_cases h : i = j <;> simp [generator, matching, h]
  all_goals norm_num

theorem star_gram (i j : ι) :
    inner ℝ (generator (star ι) i) (generator (star ι) j) = if i = j then 2 else 1 := by
  rw [inner_generator]
  by_cases h : i = j <;> simp [generator, star, h]
  all_goals norm_num

omit [DecidableEq ι] in
theorem matching_card : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by simp; omega
omit [DecidableEq ι] in
theorem star_card : Fintype.card (Option ι) = Fintype.card ι + 1 := Fintype.card_option

end
end SPLP.Forest
