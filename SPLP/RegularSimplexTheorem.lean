/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RegularSimplexTermination
import SPLP.AnchorMajor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Literal translated coordinate-simplex theorem, with affine dimension
and the actual linopt interface. Base-simplex classification is separate. -/
namespace SPLP.RegularSimplex
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def translatedVertex (p : EuclideanSpace ℝ α) (w : ℝ) (i : α) : EuclideanSpace ℝ α :=
  p + w • WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)

theorem translated_eq (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0) :
    translatedVertex p w = vertex (w⁻¹ • p) w :=
  funext (fun i => (vertex_translation p hw i).symm)

theorem translated_dimension (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0)
    (Q : Finset α) (hQ : Q.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ
      (Set.range (fun i : Q => translatedVertex p w i)))).direction = Q.card - 1 := by
  letI : Nonempty Q := ⟨⟨hQ.choose, hQ.choose_spec⟩⟩
  have hi : AffineIndependent ℝ (fun i : Q => translatedVertex p w i) := by
    rw [translated_eq p hw]
    exact (affineIndependent (w⁻¹ • p) hw).subtype _
  rw [affineSpan_convexHull, direction_affineSpan]
  have h := hi.finrank_vectorSpan_add_one
  simp only [Fintype.card_coe] at h
  omega

/-- Proposition simplexbase(2) on every literal p+w Delta_Q, including
dimensions zero and one and both signs of the nonzero scale. -/
theorem translated_linopt (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0)
    (Q : Finset α) (i₀ : Q)
    {o : EuclideanSpace ℝ α → EuclideanSpace ℝ α}
    (ho : IsVertexLinopt (fun i : Q => translatedVertex p w i) o) :
    (∃ N ≤ Q.card - 1, Nonempty (WolfeRun o (translatedVertex p w i₀) N)) ∧
    (∀ N, WolfePrefix o (translatedVertex p w i₀) N → N ≤ Q.card - 1) ∧
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ
      (Set.range (fun i : Q => translatedVertex p w i)))).direction = Q.card - 1 := by
  have ho' (y : EuclideanSpace ℝ α) : ∃ e ∈ Q, o y = vertex (w⁻¹ • p) w e := by
    obtain ⟨e, he⟩ := (ho y).1
    refine ⟨e.val, e.property, ?_⟩
    rw [translated_eq p hw] at he
    exact he.symm
  have ht := termination hw i₀.property ho'
  rw [← translated_eq p hw] at ht
  refine ⟨ht, ?_, translated_dimension p hw Q ⟨i₀.val, i₀.property⟩⟩
  intro N run
  rw [translated_eq p hw] at run
  exact prefix_bound hw i₀.property ho' run

end
end SPLP.RegularSimplex
