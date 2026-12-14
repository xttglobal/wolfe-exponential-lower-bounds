/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowOracle
import SPLP.WolfeAffineTransfer

namespace SPLP.Window
noncomputable section
open scoped Classical

def coordinateMap {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

@[simp] theorem coordinateMap_apply {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : EuclideanSpace ℝ α) (i : β) : coordinateMap e x i = x (e.symm i) := rfl

def coordinateTransfer {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    AffineNormTransfer (EuclideanSpace ℝ α) (EuclideanSpace ℝ β) where
  map := (coordinateMap e).toLinearMap.toAffineMap
  scale := 1
  offset := 0
  scale_pos := by norm_num
  inner_eq x y := by simpa using (coordinateMap e).inner_map_map x y

theorem isometry_affine_minimum {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : E ≃ₗᵢ[ℝ] G) (C : Set E) (y : E)
    (hy : y ∈ affineSpan ℝ C)
    (hmin : ∀ v ∈ affineSpan ℝ C, ‖y‖ ≤ ‖v‖)
    (huniq : ∀ v ∈ affineSpan ℝ C, ‖v‖ ≤ ‖y‖ → v = y) :
    L y ∈ affineSpan ℝ (L '' C) ∧
    (∀ v ∈ affineSpan ℝ (L '' C), ‖L y‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (L '' C), ‖v‖ ≤ ‖L y‖ → v = L y) := by
  have hspan : affineSpan ℝ (L '' C) = (affineSpan ℝ C).map L.toLinearMap.toAffineMap :=
    (AffineSubspace.map_span L.toLinearMap.toAffineMap C).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hspan]
    exact AffineSubspace.mem_map.mpr ⟨y, hy, rfl⟩
  · intro v hv
    rw [hspan] at hv
    obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hv
    simpa using hmin x hx
  · intro v hv hn
    rw [hspan] at hv
    obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hv
    have hx' : x = y := huniq x hx (by simpa using hn)
    exact congrArg L hx'

/-- Literal original coordinates: prefix indices followed by the window. -/
def originalCoordinates (q n : ℕ) :
    EuclideanSpace ℝ (Fin q ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + n)) :=
  coordinateMap finSumFinEquiv

theorem original_cube_vertex (c : ℝ) (q n : ℕ) (S : Finset (Fin q ⊕ Fin n)) :
    originalCoordinates q n (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) S) =
      cubeVertex (fun i : Fin (q + n) => Counter.width c (i.val + 1)) (S.image finSumFinEquiv) := by
  ext j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin q ⊕ Fin n ≃ Fin (q + n)).surjective j
  change coordinateMap finSumFinEquiv (cubeVertex _ S) (finSumFinEquiv i) = _
  rw [coordinateMap_apply, Equiv.symm_apply_apply]
  have hm : finSumFinEquiv i ∈ S.image finSumFinEquiv ↔ i ∈ S := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have hji : j = i := finSumFinEquiv.injective he
      simpa [hji] using hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp only [cubeVertex, PiLp.toLp_apply, hm]
  rcases i with i | i
  · simp [prefixWidths]
  · have hw : q + 1 + i.val = q + i.val + 1 := by omega
    simp [windowWidths, hw]

end
end SPLP.Window
