/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCorral
import SPLP.StarCorrection

namespace SPLP.Star
noncomputable section
open Counter

def cycleVertices (c : ℝ) (b m : ℕ) : CycleIndex b m → Space (Fin (b + 1)) :=
  embedding ∘ enlargedVertices c b m

def cycleWarm (c : ℝ) (b m : ℕ) : CycleIndex b m → ℝ :=
  transformedWeights (closedPoint c b m) (some none) (warmWeights c b m)

def cycleProjection (c : ℝ) (b m : ℕ) : CycleIndex b m → ℝ :=
  transformedWeights (projectedPoint c b m) (some none) (projectedWeights c b m)

theorem cycle_affineIndependent {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    AffineIndependent ℝ (cycleVertices c b m) :=
  (enlarged_affineIndependent hc hm).map' embedding.toAffineMap embedding_injective

theorem cycle_range (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) :
    Set.range (cycleVertices c b m) = insert (embedding (vertex (widths c b) (entering b m))) (corral c b m) := by
  rw [cycleVertices, Set.range_comp, enlarged_range c hm, Set.image_insert_eq]
  rfl

theorem cycle_maintained (c : ℝ) (b m : ℕ) (B : Finset (CycleIndex b m)) :
    maintainedSet (cycleVertices c b m) B = embedding '' maintainedSet (enlargedVertices c b m) B :=
  Set.image_comp _ _ _

theorem enlarged_projection_data {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    total (projectedPoint c b m) = ‖projectedPoint c b m‖ ^ 2 ∧
    ‖projectedPoint c b m‖ ^ 2 ≤ Fintype.card (Fin (b + 1)) := by
  have h := projected_affine_minimum hc hm
  have hu : (ones : EuclideanSpace ℝ (Fin (b + 1))) ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)) := by
    rw [← start_eq_ones c b]
    exact mem_affineSpan ℝ ⟨some none, rfl⟩
  have hd := projection_data _ hu h.1 h.2.1
  exact ⟨hd.1, hd.2.1⟩

theorem cycleWarm_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) : ∑ i, cycleWarm c b m i = 1 :=
  transformedWeights_sum _ _ _ (warmWeights_sum c hm)

theorem cycleWarm_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    weightedPoint (cycleVertices c b m) Finset.univ (cycleWarm c b m) = point c b m := by
  have h := transformedWeights_combination (closedPoint c b m) (some none) (warmWeights c b m)
    (enlargedVertices c b m) (start_eq_ones c b) (warmWeights_combination hc hm)
  simpa only [map_sum, map_smul, weightedPoint, cycleVertices, cycleWarm, point,
    Function.comp_apply] using congrArg embedding h

theorem cycleWarm_start_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    0 < cycleWarm c b m (some none) := by
  apply (transformedWeights_start_positive (counter_projection_data hc hm.le).2 _ _).mpr
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc,
    (show (1 : ℝ) + 1 = 2 by norm_num), warmWeights, Option.elim_some] using (corral_margin hc hm).2

theorem cycleWarm_none (c : ℝ) (b m : ℕ) : cycleWarm c b m none = 0 := by
  simp [cycleWarm, transformedWeights, warmWeights]

theorem cycleWarm_some_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (i : Option {j : Fin (b + 1) // j ∈ corralIndices b m}) : 0 < cycleWarm c b m (some i) := by
  cases i with
  | none => exact cycleWarm_start_pos hc hm
  | some j =>
    have h := (transformedWeights_away_positive (counter_projection_data hc hm.le).2
      (some none) (warmWeights c b m) (i := some (some j)) (by simp)).mpr (activeWeights_pos hc hm (some j))
    exact h

theorem cycleWarm_nonneg {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) : ∀ i, 0 ≤ cycleWarm c b m i := by
  intro i
  cases i with
  | none => simp only [cycleWarm_none, le_refl]
  | some j => exact (cycleWarm_some_pos hc hm j).le

theorem cycleProjection_sum (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b) : ∑ i, cycleProjection c b m i = 1 :=
  transformedWeights_sum _ _ _ (projectedWeights_sum c hm)

theorem cycleProjection_combination {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    weightedPoint (cycleVertices c b m) Finset.univ (cycleProjection c b m) =
      embedding (transformedPoint (projectedPoint c b m)) := by
  have h := transformedWeights_combination (projectedPoint c b m) (some none) (projectedWeights c b m)
    (enlargedVertices c b m) (start_eq_ones c b) (projectedWeights_combination hc hm)
  simpa only [map_sum, map_smul, weightedPoint, cycleVertices, cycleProjection,
    Function.comp_apply] using congrArg embedding h

theorem cycleProjection_start_pos {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    0 < cycleProjection c b m (some none) := by
  apply (transformedWeights_start_positive (enlarged_projection_data hc hm).2 _ _).mpr
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc,
    (show (1 : ℝ) + 1 = 2 by norm_num)] using (enlarged_margin hc hm).2

theorem cycleProjection_projection {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    AffineProjectionOn (cycleVertices c b m) Finset.univ (cycleProjection c b m) := by
  have h := projected_affine_minimum hc hm
  have hu : (ones : EuclideanSpace ℝ (Fin (b + 1))) ∈ affineSpan ℝ (Set.range (enlargedVertices c b m)) := by
    rw [← start_eq_ones c b]
    exact mem_affineSpan ℝ ⟨some none, rfl⟩
  have ht := transformed_affine_minimum _ hu h.1 h.2.1
  refine ⟨cycleProjection_sum c hm, ?_⟩
  intro v hv
  rw [cycleProjection_combination hc hm]
  apply ht.2.1 v
  rw [AffineSubspace.map_span]
  change v ∈ affineSpan ℝ (embedding '' Set.range (enlargedVertices c b m))
  simpa only [maintainedSet_univ, cycleVertices, Set.range_comp] using hv

theorem cycleProjection_unique {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {z : CycleIndex b m → ℝ} (hz : AffineProjectionOn (cycleVertices c b m) Finset.univ z) :
    z = cycleProjection c b m := by
  apply transformedWeights_unique (enlargedVertices c b m) (enlarged_affineIndependent hc hm)
    (some none) (start_eq_ones c b) (projectedWeights c b m) (projectedWeights_sum c hm)
    (projectedWeights_combination hc hm) (projected_affine_minimum hc hm).2.1 z hz.1
  simpa only [maintainedSet_univ, weightedPoint, cycleVertices, Function.comp_apply] using hz.2

end
end SPLP.Star
