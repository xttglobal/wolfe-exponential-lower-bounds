/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUniqueUpdates

namespace SPLP
noncomputable section
open scoped Classical

/-- Every minimizing input vertex equals the actual oracle output. Labels
may repeat; this expresses uniqueness of the vertex, not of its label. -/
def UniqueVertexOracleAt {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : κ → E) (o : E → E) (y : E) : Prop :=
  ∀ i, (∀ j, inner ℝ (p i) y ≤ inner ℝ (p j) y) → p i = o y

namespace Window

theorem unique_rows_optimal_support {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (hu : UniqueRows F) (S : Finset (Fin q ⊕ Fin n))
    (hs : ∀ T, inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) S)
        (point (prefixWidths c q) (windowWidths c q n) F) ≤
      inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) T)
        (point (prefixWidths c q) (windowWidths c q n) F)) :
    S = enteringSupport (negativeSupport F) := by
  obtain ⟨hp, hin, hout⟩ := (exponential_optimal_support_iff hc hq n F S).mp hs
  ext i
  rcases i with i | i
  · simp [enteringSupport, hp i]
  · constructor
    · intro hi
      have hg := lt_of_le_of_ne (hin i hi) (hu i)
      simpa [enteringSupport, negativeSupport] using hg
    · intro hi
      have hg : F.gamma i < 0 := by simpa [enteringSupport, negativeSupport] using hi
      by_contra hn
      exact (not_le_of_gt hg) (hout i hn)

/-- Uniqueness of a real full-box oracle call is equivalent to having no
zero gamma coordinates; it is not assumed as a combinatorial certificate. -/
theorem unique_oracle_iff {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n)}
    (ho : IsVertexLinopt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) o) :
    UniqueVertexOracleAt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) o
      (point (prefixWidths c q) (windowWidths c q n) F) ↔ UniqueRows F := by
  constructor
  · intro hu i hi
    have h0 := tie_support_optimal hc hq n F ∅ (Finset.empty_subset _)
    simp only [Finset.union_empty] at h0
    have h1 := tie_support_optimal hc hq n F {i} (by
      intro j hj
      have he := Finset.mem_singleton.mp hj
      subst j
      simpa [zeroSupport] using hi)
    have he := (hu _ h0).trans (hu _ h1).symm
    have hec := congrArg (fun y : EuclideanSpace ℝ (Fin q ⊕ Fin n) => y (Sum.inr i)) he
    simp [cubeVertex, enteringSupport, negativeSupport, hi] at hec
    have hw := (exponential_separated hc q n).window_pos i
    linarith
  · intro hu S hS
    let y := point (prefixWidths c q) (windowWidths c q n) F
    obtain ⟨T, hT⟩ := (ho y).1
    have hm : ∀ U, inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) T) y ≤
        inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) U) y := by
      rw [hT]
      exact (ho y).2
    have heS := unique_rows_optimal_support hc hq n F hu S hS
    have heT := unique_rows_optimal_support hc hq n F hu T hm
    change _ = o y
    rw [← hT, heS, heT]

theorem optimal_isometry_iff {E G ι κ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] G) (p : ι → E) (p' : κ → G) (hrange : L '' Set.range p = Set.range p') (v y : E) :
    (∀ j, inner ℝ (L v) (L y) ≤ inner ℝ (p' j) (L y)) ↔
      (∀ i, inner ℝ v y ≤ inner ℝ (p i) y) := by
  constructor
  · intro h i
    have hm : L (p i) ∈ Set.range p' := by rw [← hrange]; exact ⟨p i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hm
    have hh := h j
    simpa only [hj, L.inner_map_map] using hh
  · intro h j
    have hm : p' j ∈ L '' Set.range p := by rw [hrange]; exact Set.mem_range_self j
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hm
    simpa only [← hi, L.inner_map_map] using h i

theorem unique_isometry_iff {E G ι κ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : E ≃ₗᵢ[ℝ] G) (p : ι → E) (p' : κ → G) (o : G → G)
    (hrange : L '' Set.range p = Set.range p') (y : E) :
    UniqueVertexOracleAt p (pullbackOracle L o) y ↔ UniqueVertexOracleAt p' o (L y) := by
  constructor
  · intro h j hj
    have hm : p' j ∈ L '' Set.range p := by rw [hrange]; exact Set.mem_range_self j
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hm
    have hmin := (optimal_isometry_iff L p p' hrange (p i) y).mp (by simpa only [hi] using hj)
    have he := congrArg L (h i hmin)
    simpa only [hi, pullbackOracle, L.apply_symm_apply] using he
  · intro h i hi
    have hm : L (p i) ∈ Set.range p' := by rw [← hrange]; exact ⟨p i, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hm
    have hmin := (optimal_isometry_iff L p p' hrange (p i) y).mpr hi
    have he := h j (by simpa only [hj] using hmin)
    apply L.injective
    simpa only [pullbackOracle, L.apply_symm_apply, hj] using he

theorem fixed_unique_oracle_iff {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n k : ℕ) (hk : q + n = k) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o) :
    UniqueVertexOracleAt (boxVertices c k) o
      (fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)) ↔ UniqueRows F := by
  rw [← unique_isometry_iff (fixedCoordinates q n k hk) _ _ o (fixed_cube_range c q n k hk)]
  exact unique_oracle_iff hc hq n F (fixed_oracle_linopt c q n k hk o ho)

end Window
end
end SPLP
