/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestOrders
import SPLP.BlockVertices

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateBox_eq_pi (A B : ι → ℝ) :
    coordinateBox A B = Set.univ.pi (fun j => Set.Icc (-B j) (A j)) := by
  ext s
  simp only [coordinateBox, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateBox_extremePoints (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j) :
    (coordinateBox A B).extremePoints ℝ = {s | ∀ j, s j = -B j ∨ s j = A j} := by
  rw [coordinateBox_eq_pi, extremePoints_pi]
  have hj (j : ι) : (Set.Icc (-B j) (A j)).extremePoints ℝ = {-B j, A j} :=
    Set.extremePoints_Icc (by linarith [hAB j])
  simp only [hj]
  ext s
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]

theorem basePolytope_extremePoints (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j) :
    (basePolytope (setFunction F A B)).extremePoints ℝ =
      embed F '' {s | ∀ j, s j = -B j ∨ s j = A j} := by
  rw [basePolytope_eq_image F hF]
  change ((embed F).toAffineMap '' coordinateBox A B).extremePoints ℝ = _
  rw [extremePoints_affine_image _ (embed_injective F hF), coordinateBox_extremePoints A B hAB]
  rfl

def corner (A B : ι → ℝ) (ε : ι → Bool) : ι → ℝ := fun j => if ε j then A j else -B j

omit [Fintype ι] [DecidableEq ι] in
theorem corner_injective (A B : ι → ℝ) (hAB : ∀ j, 0 < A j + B j) :
    Function.Injective (corner A B) := by
  intro ε δ h
  funext j
  have hj := congrFun h j
  have hpos := hAB j
  cases he : ε j <;> cases hd : δ j <;> simp_all [corner]; linarith [hAB j]

omit [Fintype ι] [DecidableEq ι] in
theorem corner_range (A B : ι → ℝ) :
    Set.range (corner A B) = {s | ∀ j, s j = -B j ∨ s j = A j} := by
  ext s
  constructor
  · rintro ⟨ε, rfl⟩ j
    cases h : ε j <;> simp [corner, h]
  · intro hs
    refine ⟨fun j => decide (s j = A j), ?_⟩
    funext j
    change (if decide (s j = A j) = true then A j else -B j) = s j
    simp only [decide_eq_true_eq]
    split_ifs with hj
    · exact hj.symm
    · exact ((hs j).resolve_right hj).symm

theorem basePolytope_vertices_range (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 ≤ A j + B j) :
    (basePolytope (setFunction F A B)).extremePoints ℝ = Set.range (fun ε => embed F (corner A B ε)) := by
  rw [basePolytope_extremePoints F hF A B hAB, ← corner_range, ← Set.range_comp]
  rfl

theorem number_of_vertices (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 < A j + B j) :
    ((basePolytope (setFunction F A B)).extremePoints ℝ).ncard = 2 ^ Fintype.card ι := by
  rw [basePolytope_vertices_range F hF A B (fun j => (hAB j).le)]
  change (Set.range ((embed F) ∘ corner A B)).ncard = _
  rw [Set.ncard_range_of_injective ((embed_injective F hF).comp (corner_injective A B hAB)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

theorem every_corner_greedy (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (ε : ι → Bool) :
    ∃ rank : α → ℕ, Function.Injective rank ∧
      greedyVertex (setFunction F A B) rank = embed F (corner A B ε) := by
  obtain ⟨rank, hrank, h⟩ := exists_order_with_edges F hF (Finset.univ.filter (fun j => ε j = true))
  refine ⟨rank, hrank, ?_⟩
  rw [greedy_eq_embed F A B rank hrank]
  apply congrArg (embed F)
  funext j
  have hj : rank (F.tail j) < rank (F.head j) ↔ ε j = true := by simpa using h j
  simp only [greedyCoefficients, corner, hj]

end
end SPLP.Forest
