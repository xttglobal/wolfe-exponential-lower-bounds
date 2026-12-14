/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestBase
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def coefficientMap (F : OrientedGraph α ι) : EuclideanSpace ℝ α →ₗ[ℝ] (ι → ℝ) where
  toFun x j := ∑ v ∈ cut F j, x v
  map_add' x y := by ext j; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext j; simp [Finset.mul_sum]

theorem coefficientMap_embed (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic) (s : ι → ℝ) :
    coefficientMap F (embed F s) = s := by
  funext j
  exact embed_cut_sum F hF s j

def openBox (A B : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi (fun j => Set.Ioo (-B j) (A j))

theorem openBox_isOpen (A B : ι → ℝ) : IsOpen (openBox A B) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

omit [Fintype ι] in
theorem zero_mem_openBox (A B : ι → ℝ) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j) :
    (0 : ι → ℝ) ∈ openBox A B := by
  intro j _
  exact ⟨by simpa using neg_neg_of_pos (hB j), hA j⟩

omit [Fintype ι] in
theorem openBox_subset (A B : ι → ℝ) : openBox A B ⊆ coordinateBox A B := by
  intro s hs j
  exact ⟨(hs j (Set.mem_univ _)).1.le, (hs j (Set.mem_univ _)).2.le⟩

theorem coordinateBox_affineSpan (A B : ι → ℝ) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j) :
    affineSpan ℝ (coordinateBox A B) = ⊤ := by
  have h := (openBox_isOpen A B).affineSpan_eq_top ⟨0, zero_mem_openBox A B hA hB⟩
  exact top_unique (h ▸ affineSpan_mono ℝ (openBox_subset A B))

omit [Fintype α] in
theorem embed_range (F : OrientedGraph α ι) :
    (embed F).range = Submodule.span ℝ (Set.range (generator F)) := by
  exact Fintype.range_linearCombination ℝ (generator F)

/-- The affine hull assertion in the forest-family lemma, for strict
positive widths on both sides of the origin. -/
theorem basePolytope_affineSpan (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j) :
    affineSpan ℝ (basePolytope (setFunction F A B)) =
      (Submodule.span ℝ (Set.range (generator F))).toAffineSubspace := by
  rw [basePolytope_eq_image F hF]
  change affineSpan ℝ ((embed F).toAffineMap '' coordinateBox A B) = _
  rw [← AffineSubspace.map_span, coordinateBox_affineSpan A B hA hB, ← embed_range]
  ext x
  simp [AffineSubspace.mem_map, LinearMap.mem_range]

theorem zero_mem_basePolytope (F : OrientedGraph α ι) (A B : ι → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) :
    (0 : EuclideanSpace ℝ α) ∈ basePolytope (setFunction F A B) := by
  refine ⟨by simp, ?_⟩
  intro S
  simpa using setFunction_nonneg F A B hA hB S

/-- A relative open neighborhood is obtained by imposing strict bounds on
the continuous cut-coefficient map. No ambient full-dimensionality is assumed. -/
theorem zero_mem_intrinsicInterior (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j) :
    (0 : EuclideanSpace ℝ α) ∈ intrinsicInterior ℝ (basePolytope (setFunction F A B)) := by
  let P := basePolytope (setFunction F A B)
  let K := affineSpan ℝ P
  have h0 : (0 : EuclideanSpace ℝ α) ∈ K :=
    mem_affineSpan ℝ (zero_mem_basePolytope F A B (fun j => (hA j).le) (fun j => (hB j).le))
  have hcont : Continuous (fun x : K => coefficientMap F (x : EuclideanSpace ℝ α)) :=
    (coefficientMap F).continuous_of_finiteDimensional.comp continuous_subtype_val
  have hopen := (openBox_isOpen A B).preimage hcont
  have hz : (⟨0, h0⟩ : K) ∈ (fun x : K => coefficientMap F (x : EuclideanSpace ℝ α)) ⁻¹' openBox A B := by
    simpa using zero_mem_openBox A B hA hB
  apply (mem_intrinsicInterior).mpr
  refine ⟨⟨0, h0⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (hopen.mem_nhds hz)
  intro x hx
  have hxK := x.property
  change (x : EuclideanSpace ℝ α) ∈ affineSpan ℝ (basePolytope (setFunction F A B)) at hxK
  rw [basePolytope_affineSpan F hF A B hA hB, ← embed_range] at hxK
  obtain ⟨s, hs⟩ := hxK
  have hx' : s ∈ openBox A B := by
    change coefficientMap F (x : EuclideanSpace ℝ α) ∈ openBox A B at hx
    rw [← hs, coefficientMap_embed F hF] at hx
    exact hx
  change (x : EuclideanSpace ℝ α) ∈ P
  rw [← hs]
  exact embed_mem_basePolytope F A B (openBox_subset A B hx')

end
end SPLP.Forest
