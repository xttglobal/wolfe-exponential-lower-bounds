/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockBase
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Oriented forest generators and the separating cut for each edge. -/
namespace SPLP.Forest
noncomputable section
open scoped Classical

/-- A labelled orientation of all edges of a simple graph. The enumeration
is part of the input, just as the manuscript labels edges 1,...,r. -/
structure OrientedGraph (α ι : Type) where
  graph : SimpleGraph α
  tail : ι → α
  head : ι → α
  adjacent : ∀ j, graph.Adj (tail j) (head j)
  edge_injective : Function.Injective (fun j => s(tail j, head j))
  edge_complete : ∀ u v, graph.Adj u v → ∃ j, s(tail j, head j) = s(u, v)

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

def generator (F : OrientedGraph α ι) (j : ι) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun v => (if v = F.tail j then 1 else 0) - if v = F.head j then 1 else 0)

def embed (F : OrientedGraph α ι) : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ α where
  toFun s := ∑ j, s j • generator F j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c s := by simp [Finset.smul_sum, smul_smul]

/-- The tail component after removing edge j. Acyclicity will force the
head outside and both endpoints of every other edge on the same side. -/
def cut (F : OrientedGraph α ι) (j : ι) : Finset α :=
  Finset.univ.filter (fun v => (F.graph.deleteEdges {s(F.tail j, F.head j)}).Reachable (F.tail j) v)

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem tail_mem_cut (F : OrientedGraph α ι) (j : ι) : F.tail j ∈ cut F j := by
  simp [cut]

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem head_not_mem_cut (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (j : ι) :
    F.head j ∉ cut F j := by
  have h := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hF (F.adjacent j)
  simpa only [cut, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isBridge_iff] using h

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem other_edge_cut_iff (F : OrientedGraph α ι) {i j : ι} (hij : i ≠ j) :
    F.tail i ∈ cut F j ↔ F.head i ∈ cut F j := by
  have hadj : (F.graph.deleteEdges {s(F.tail j, F.head j)}).Adj (F.tail i) (F.head i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    exact ⟨F.adjacent i, by simpa only [Set.mem_singleton_iff] using fun h => hij (F.edge_injective h)⟩
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem generator_subset_sum (F : OrientedGraph α ι) (j : ι) (S : Finset α) :
    (∑ v ∈ S, generator F j v) =
      (if F.tail j ∈ S then 1 else 0) - if F.head j ∈ S then 1 else 0 := by
  simp [generator, Finset.sum_sub_distrib, Finset.sum_ite_eq']

omit [Fintype ι] in
theorem generator_cut_sum (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (i j : ι) :
    (∑ v ∈ cut F j, generator F i v) = if i = j then 1 else 0 := by
  rw [generator_subset_sum]
  by_cases hij : i = j
  · subst i
    simp [tail_mem_cut, head_not_mem_cut F hF]
  · rw [if_neg hij]
    have heq := other_edge_cut_iff F hij
    simp [heq]

/-- Every coefficient is recovered by a literal subset sum in vertex space. -/
theorem embed_cut_sum (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (s : ι → ℝ) (j : ι) :
    (∑ v ∈ cut F j, embed F s v) = s j := by
  change (∑ v ∈ cut F j, (∑ i, s i • generator F i) v) = s j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, generator_cut_sum F hF]
  simp

theorem embed_injective (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) :
    Function.Injective (embed F) := by
  intro s t h
  funext j
  have hh := congrArg (fun x : EuclideanSpace ℝ α => ∑ v ∈ cut F j, x v) h
  simpa only [embed_cut_sum F hF] using hh

/-- Independence is derived from graph acyclicity, not included as an
additional geometric hypothesis on a purported forest. -/
theorem generators_independent (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) :
    LinearIndependent ℝ (generator F) := by
  rw [Fintype.linearIndependent_iff]
  intro s hs j
  have h : embed F s = embed F 0 := by rw [map_zero]; exact hs
  exact congrFun (embed_injective F hF h) j

end
end SPLP.Forest
