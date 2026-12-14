/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockBase
import Mathlib.Analysis.Convex.Strict.Extreme

namespace SPLP
noncomputable section

/-- Injective affine maps carry exactly the extreme points of a set to the
extreme points of its image, including embeddings in a larger ambient space. -/
theorem extremePoints_affine_image {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (C : Set E) :
    (f '' C).extremePoints ℝ = f '' C.extremePoints ℝ := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hseg
    apply hf
    apply hy.2 (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    rw [← image_openSegment ℝ f]
    exact Set.mem_image_of_mem _ hseg
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem _ hx.1, ?_⟩
    rintro a ⟨u, hu, rfl⟩ b ⟨v, hv, rfl⟩ hseg
    rw [← image_openSegment ℝ f] at hseg
    obtain ⟨z, hz, hzx⟩ := hseg
    have heq := hf hzx
    subst z
    exact congrArg f (hx.2 hu hv hz)

namespace Block
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- Endpoint characterization of the vertices of a real coordinate box. -/
theorem coordinateBox_extremePoints (A B σ : ι → ℝ) (h : ∀ j, σ j ≤ A j + B j) :
    (coordinateBox A B σ).extremePoints ℝ =
      {s | ∀ j, s j = σ j / 2 - B j ∨ s j = A j - σ j / 2} := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let P : Set (ι → ℝ) := Set.univ.pi (fun j => Set.Icc (σ j / 2 - B j) (A j - σ j / 2))
  have himage : coordinateBox A B σ = e '' P := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun j _ => hx j, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact fun j => hx j (Set.mem_univ _)
  rw [himage, ← image_extremePoints e P]
  have hp : P.extremePoints ℝ = Set.univ.pi (fun j => ({σ j / 2 - B j, A j - σ j / 2} : Set ℝ)) := by
    dsimp only [P]
    rw [extremePoints_pi]
    congr 1
    funext j
    apply Set.extremePoints_Icc
    linarith [h j]
  rw [hp]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩ j
    exact hs j (Set.mem_univ _)
  · intro hx
    exact ⟨WithLp.ofLp x, fun j _ => hx j, rfl⟩

variable [DecidableEq ι]

theorem basePolytope_extremePoints (A B σ : ι → ℝ) (h : ∀ j, σ j ≤ A j + B j) :
    (basePolytope (setFunction A B σ)).extremePoints ℝ =
      embedding σ '' {s : EuclideanSpace ℝ ι |
        ∀ j, s j = σ j / 2 - B j ∨ s j = A j - σ j / 2} := by
  rw [basePolytope_eq_image, extremePoints_affine_image (embedding σ) (transfer σ).injective,
    coordinateBox_extremePoints A B σ h]

end Block
end
end SPLP
