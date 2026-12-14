/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestCuts
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

def component (F : OrientedGraph α ι) (c : F.graph.ConnectedComponent) : Finset α :=
  Finset.univ.filter (fun v => F.graph.connectedComponentMk v = c)

omit [Fintype ι] [DecidableEq ι] in
theorem inner_generator (F : OrientedGraph α ι) (j : ι) (z : EuclideanSpace ℝ α) :
    inner ℝ (generator F j) z = z (F.tail j) - z (F.head j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ v, z v * ((if v = F.tail j then 1 else 0) - if v = F.head j then 1 else 0)) = _
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem constant_on_reachable (F : OrientedGraph α ι) (z : α → ℝ)
    (hz : ∀ j, z (F.tail j) = z (F.head j)) {u v : α} (h : F.graph.Reachable u v) :
    z u = z v := by
  have hadj {a b : α} (hab : F.graph.Adj a b) : z a = z b := by
    obtain ⟨j, hj⟩ := F.edge_complete a b hab
    rcases Sym2.eq_iff.mp hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂] using hz j
    · simpa only [h₁, h₂] using (hz j).symm
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (hadj ha).trans ih

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
/-- Component balance forces orthogonality to every vector constant along
edges. This includes isolated vertices and disconnected graphs. -/
theorem inner_zero_of_component_sums (F : OrientedGraph α ι) (x z : EuclideanSpace ℝ α)
    (hx : ∀ c, ∑ v ∈ component F c, x v = 0)
    (hz : ∀ j, z (F.tail j) = z (F.head j)) : inner ℝ z x = 0 := by
  letI : Fintype F.graph.ConnectedComponent := Fintype.ofFinite _
  have hc (c : F.graph.ConnectedComponent) : ∑ v ∈ component F c, x v * z v = 0 := by
    obtain ⟨r, hr⟩ := c.exists_rep
    have hconst (v : α) (hv : v ∈ component F c) : z v = z r := by
      have hv' := (Finset.mem_filter.mp hv).2
      exact constant_on_reachable F z hz (SimpleGraph.ConnectedComponent.exact (hv'.trans hr.symm))
    calc
      _ = ∑ v ∈ component F c, x v * z r :=
        Finset.sum_congr rfl (fun v hv => congrArg (fun a : ℝ => x v * a) (hconst v hv))
      _ = 0 := by rw [← Finset.sum_mul, hx c, zero_mul]
  calc
    inner ℝ z x = ∑ v, x v * z v := by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    _ = ∑ c : F.graph.ConnectedComponent, ∑ v ∈ component F c, x v * z v := by
      simp only [component, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = 0 := Finset.sum_eq_zero (fun c _ => hc c)

omit [Fintype ι] [DecidableEq ι] in
/-- The edge span is exactly the subspace with zero total in every connected
component. The proof works for arbitrary graphs; acyclicity is unnecessary. -/
theorem mem_span_of_component_sums (F : OrientedGraph α ι) (x : EuclideanSpace ℝ α)
    (hx : ∀ c, ∑ v ∈ component F c, x v = 0) :
    x ∈ Submodule.span ℝ (Set.range (generator F)) := by
  let K := Submodule.span ℝ (Set.range (generator F))
  have hx' : x ∈ Kᗮᗮ := by
    apply (Kᗮ.mem_orthogonal x).mpr
    intro z hz
    apply inner_zero_of_component_sums F x z hx
    intro j
    have h := (K.mem_orthogonal z).mp hz (generator F j)
      (Submodule.subset_span (Set.mem_range_self j))
    rw [inner_generator] at h
    exact sub_eq_zero.mp h
  rwa [K.orthogonal_orthogonal] at hx'

omit [DecidableEq ι] in
theorem exists_coefficients_of_component_sums (F : OrientedGraph α ι) (x : EuclideanSpace ℝ α)
    (hx : ∀ c, ∑ v ∈ component F c, x v = 0) : ∃ s : ι → ℝ, embed F s = x := by
  have h := mem_span_of_component_sums F x hx
  simpa only [embed, LinearMap.coe_mk, AddHom.coe_mk] using
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp h

end
end SPLP.Forest
