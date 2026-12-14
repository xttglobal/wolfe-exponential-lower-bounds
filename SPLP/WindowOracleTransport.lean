/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMajorBranches

namespace SPLP.Window
noncomputable section
open scoped Classical

def boxVertices (c : ℝ) (k : ℕ) : Finset (Fin k) → EuclideanSpace ℝ (Fin k) :=
  cubeVertex (fun i => Counter.width c (i.val + 1))

theorem fixed_cube_vertex (c : ℝ) (q n k : ℕ) (hk : q + n = k) (S : Finset (Fin q ⊕ Fin n)) :
    fixedCoordinates q n k hk (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) S) =
      boxVertices c k (S.image (fixedEquiv q n k hk)) := by
  subst k
  simpa [fixedCoordinates, fixedEquiv, originalCoordinates, boxVertices] using original_cube_vertex c q n S

theorem fixed_cube_range (c : ℝ) (q n k : ℕ) (hk : q + n = k) :
    fixedCoordinates q n k hk '' Set.range (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) =
      Set.range (boxVertices c k) := by
  ext y
  constructor
  · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
    exact ⟨S.image (fixedEquiv q n k hk), (fixed_cube_vertex c q n k hk S).symm⟩
  · rintro ⟨S, rfl⟩
    let T := S.image (fixedEquiv q n k hk).symm
    refine ⟨cubeVertex _ T, ⟨T, rfl⟩, ?_⟩
    rw [fixed_cube_vertex]
    congr 1
    simp [T, Finset.image_image]

def pullbackOracle {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : E ≃ₗᵢ[ℝ] G) (o : G → G) : E → E :=
  fun y => L.symm (o (L y))

theorem pullback_vertex_linopt {E G ι κ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] G) (p : ι → E) (p' : κ → G) (o : G → G)
    (hrange : L '' Set.range p = Set.range p') (ho : IsVertexLinopt p' o) :
    IsVertexLinopt p (pullbackOracle L o) := by
  intro y
  have hm : o (L y) ∈ L '' Set.range p := by rw [hrange]; exact (ho (L y)).1
  obtain ⟨x, ⟨i, rfl⟩, hx⟩ := hm
  have he : pullbackOracle L o y = p i := by
    unfold pullbackOracle
    rw [← hx, L.symm_apply_apply]
  refine ⟨⟨i, he.symm⟩, ?_⟩
  intro j
  have hj : L (p j) ∈ Set.range p' := by rw [← hrange]; exact ⟨p j, ⟨j, rfl⟩, rfl⟩
  obtain ⟨j', hj'⟩ := hj
  have hh := (ho (L y)).2 j'
  rw [hj', ← hx, L.inner_map_map, L.inner_map_map] at hh
  simpa only [he] using hh

theorem fixed_oracle_linopt (c : ℝ) (q n k : ℕ) (hk : q + n = k)
    (o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (ho : IsVertexLinopt (boxVertices c k) o) :
    IsVertexLinopt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)))
      (pullbackOracle (fixedCoordinates q n k hk) o) :=
  pullback_vertex_linopt _ _ _ o (fixed_cube_range c q n k hk) ho

/-- An arbitrary actual major cycle in original coordinates pulls back to
the identical local algorithm; its output stays in the transported family. -/
theorem fixed_major_pullback (q n k : ℕ) (hk : q + n = k)
    (o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (C : Set (EuclideanSpace ℝ (Fin q ⊕ Fin n))) (y : EuclideanSpace ℝ (Fin q ⊕ Fin n))
    {C' : Set (EuclideanSpace ℝ (Fin k))} {y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (run : WolfeMajorCycle o (fixedCoordinates q n k hk '' C) (fixedCoordinates q n k hk y) C' y' m) :
    ∃ D z, WolfeMajorCycle (pullbackOracle (fixedCoordinates q n k hk) o) C y D z m ∧
      C' = fixedCoordinates q n k hk '' D ∧ y' = fixedCoordinates q n k hk z := by
  let T := coordinateTransfer (fixedEquiv q n k hk)
  have hc (x : EuclideanSpace ℝ (Fin q ⊕ Fin n)) :
      o (T.map x) = T.map (pullbackOracle (fixedCoordinates q n k hk) o x) := by
    exact ((fixedCoordinates q n k hk).apply_symm_apply _).symm
  exact T.majorCycle_pullback hc run

end
end SPLP.Window
