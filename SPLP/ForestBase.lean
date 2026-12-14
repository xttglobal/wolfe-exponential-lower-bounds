/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestSpan

/-! Literal base polytopes of sums of oriented two-element functions. -/
namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def edgeValue (F : OrientedGraph α ι) (A B : ι → ℝ) (S : Finset α) (j : ι) : ℝ :=
  if F.tail j ∈ S then (if F.head j ∈ S then 0 else A j)
  else if F.head j ∈ S then B j else 0

def setFunction (F : OrientedGraph α ι) (A B : ι → ℝ) (S : Finset α) : ℝ :=
  ∑ j, edgeValue F A B S j

omit [Fintype α] in
@[simp] theorem setFunction_empty (F : OrientedGraph α ι) (A B : ι → ℝ) :
    setFunction F A B ∅ = 0 := by simp [setFunction, edgeValue]

@[simp] theorem setFunction_univ (F : OrientedGraph α ι) (A B : ι → ℝ) :
    setFunction F A B Finset.univ = 0 := by simp [setFunction, edgeValue]

omit [Fintype α] in
theorem setFunction_nonneg (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) (S : Finset α) : 0 ≤ setFunction F A B S := by
  apply Finset.sum_nonneg
  intro j _
  unfold edgeValue
  split_ifs <;> simp_all

omit [Fintype α] in
theorem setFunction_submodular (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hAB : ∀ j, 0 ≤ A j + B j) (S T : Finset α) :
    setFunction F A B (S ∪ T) + setFunction F A B (S ∩ T) ≤
      setFunction F A B S + setFunction F A B T := by
  unfold setFunction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := hAB j
  by_cases haS : F.tail j ∈ S <;> by_cases hbS : F.head j ∈ S <;>
    by_cases haT : F.tail j ∈ T <;> by_cases hbT : F.head j ∈ T <;>
    simp [edgeValue, haS, hbS, haT, hbT] <;> linarith

omit [Fintype α] in
theorem setFunction_zero_of_no_crossing (F : OrientedGraph α ι) (A B : ι → ℝ)
    (S : Finset α) (hS : ∀ j, F.tail j ∈ S ↔ F.head j ∈ S) : setFunction F A B S = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hh : F.head j ∈ S <;> simp [edgeValue, hS j, hh]

omit [Fintype ι] [DecidableEq α] in
theorem component_edge_iff (F : OrientedGraph α ι) (c : F.graph.ConnectedComponent) (j : ι) :
    F.tail j ∈ component F c ↔ F.head j ∈ component F c := by
  simp only [component, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (F.adjacent j)]

theorem component_sums_zero (F : OrientedGraph α ι) (A B : ι → ℝ) {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope (setFunction F A B)) (c : F.graph.ConnectedComponent) :
    ∑ v ∈ component F c, x v = 0 := by
  have hc := setFunction_zero_of_no_crossing F A B (component F c) (component_edge_iff F c)
  have hcc := setFunction_zero_of_no_crossing F A B (Finset.univ \ component F c) (by
    intro j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, component_edge_iff F c j])
  have h₁ := hx.2 (component F c)
  have h₂ := hx.2 (Finset.univ \ component F c)
  have hs := Finset.sum_sdiff (f := fun v => x v) (Finset.subset_univ (component F c))
  rw [hc] at h₁
  rw [hcc] at h₂
  have ht : (∑ v, x v) = 0 := by simpa using hx.1
  linarith

theorem setFunction_cut (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (A B : ι → ℝ) (j : ι) :
    setFunction F A B (cut F j) = A j := by
  unfold setFunction
  rw [Finset.sum_eq_single j]
  · simp [edgeValue, tail_mem_cut, head_not_mem_cut F hF]
  · intro i _ hij
    by_cases hh : F.head i ∈ cut F j <;> simp [edgeValue, other_edge_cut_iff F hij, hh]
  · simp

theorem setFunction_compl_cut (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (A B : ι → ℝ) (j : ι) :
    setFunction F A B (Finset.univ \ cut F j) = B j := by
  unfold setFunction
  rw [Finset.sum_eq_single j]
  · simp [edgeValue, tail_mem_cut, head_not_mem_cut F hF]
  · intro i _ hij
    by_cases hh : F.head i ∈ cut F j <;> simp [edgeValue, other_edge_cut_iff F hij, hh]
  · simp

omit [Fintype α] in
theorem embed_subset_sum (F : OrientedGraph α ι) (s : ι → ℝ) (S : Finset α) :
    (∑ v ∈ S, embed F s v) =
      ∑ j, s j * ((if F.tail j ∈ S then 1 else 0) - if F.head j ∈ S then 1 else 0) := by
  change (∑ v ∈ S, (∑ j, s j • generator F j) v) = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, generator_subset_sum]

@[simp] theorem embed_total (F : OrientedGraph α ι) (s : ι → ℝ) : ∑ v, embed F s v = 0 := by
  rw [embed_subset_sum]
  simp

def coordinateBox (A B : ι → ℝ) : Set (ι → ℝ) := {s | ∀ j, -B j ≤ s j ∧ s j ≤ A j}

theorem embed_mem_basePolytope (F : OrientedGraph α ι) (A B : ι → ℝ) {s : ι → ℝ}
    (hs : s ∈ coordinateBox A B) : embed F s ∈ basePolytope (setFunction F A B) := by
  refine ⟨by simp, ?_⟩
  intro S
  rw [embed_subset_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hl, hu⟩ := hs j
  unfold edgeValue
  split_ifs <;> simp_all; linarith

/-- The complete literal base-polytope/box identity, for every oriented
forest including disconnected forests, isolated vertices and no-edge inputs. -/
theorem basePolytope_eq_image (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (A B : ι → ℝ) :
    basePolytope (setFunction F A B) = embed F '' coordinateBox A B := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, rfl⟩ := exists_coefficients_of_component_sums F x (component_sums_zero F A B hx)
    refine ⟨s, ?_, rfl⟩
    intro j
    have hu := hx.2 (cut F j)
    rw [setFunction_cut F hF, embed_cut_sum F hF] at hu
    have hl := hx.2 (Finset.univ \ cut F j)
    rw [setFunction_compl_cut F hF] at hl
    have hs := Finset.sum_sdiff (f := fun v => embed F s v) (Finset.subset_univ (cut F j))
    rw [embed_cut_sum F hF, embed_total] at hs
    exact ⟨by linarith, hu⟩
  · rintro ⟨s, hs, rfl⟩
    exact embed_mem_basePolytope F A B hs

end
end SPLP.Forest
