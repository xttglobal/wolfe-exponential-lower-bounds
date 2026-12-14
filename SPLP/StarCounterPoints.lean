/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMargin

/-! Explicit star iterates, their positive corral representations, and their
historical optimality certificate. The star correction loop is separate. -/

namespace SPLP.Star
noncomputable section
open Counter

@[simp] theorem transformedPoint_zero {ι : Type} [Fintype ι] : transformedPoint (0 : EuclideanSpace ℝ ι) = 0 := by
  have hr : (Fintype.card ι + 1 : ℝ) ≠ 0 := by positivity
  simp [transformedPoint, factor, hr]

@[simp] theorem transformedPoint_ones {ι : Type} [Fintype ι] : transformedPoint (ones : EuclideanSpace ℝ ι) = ones := by
  rw [transformedPoint, ← add_smul]
  simp

/-- The box projection data, including both endpoints, with no conditional
stationarity assumptions left over. -/
theorem counter_projection_data {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    total (closedPoint c b m) = ‖closedPoint c b m‖ ^ 2 ∧
    ‖closedPoint c b m‖ ^ 2 ≤ Fintype.card (Fin (b + 1)) := by
  by_cases hterm : m = 2 ^ b
  · subst m
    simp [total]
    positivity
  · have hm' : m < 2 ^ b := by omega
    have hmin := closedPoint_affine_minimum hc hm'
    have hu : (ones : EuclideanSpace ℝ (Fin (b + 1))) ∈
        affineSpan ℝ (Set.range (activeCorralVertices c b m)) := by
      rw [← start_eq_ones c b]
      exact mem_affineSpan ℝ ⟨none, rfl⟩
    exact ⟨(projection_data _ hu hmin.1 hmin.2.1).1, (projection_data _ hu hmin.1 hmin.2.1).2.1⟩

/-- A positive source corral stays a corral hull after the star transformation
whenever its starting coefficient satisfies the proved positivity margin. -/
theorem transformed_convexHull {ι : Type} [Fintype ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ ι) (a : κ) (ha : p a = ones) (w : κ → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hp : ∑ i, w i • p i = y) (hη : ‖y‖ ^ 2 ≤ Fintype.card ι)
    (hmargin : ‖y‖ ^ 2 < (Fintype.card ι + 1) * w a) :
    embedding (transformedPoint y) ∈ convexHull ℝ (embedding '' Set.range p) := by
  have hpos (i : κ) : 0 < transformedWeights y a w i := by
    by_cases hi : i = a
    · subst i
      exact (transformedWeights_start_positive hη a w).mpr hmargin
    · exact (transformedWeights_away_positive hη a w hi).mpr (hw i)
  have hcombo : (∑ i, transformedWeights y a w i • embedding (p i)) = embedding (transformedPoint y) := by
    simpa only [map_sum, map_smul] using
      congrArg embedding (transformedWeights_combination y a w p ha hp)
  exact mem_convexHull_of_exists_fintype (transformedWeights y a w) (embedding ∘ p)
    (fun i => (hpos i).le) (transformedWeights_sum y a w hs)
    (fun i => Set.mem_image_of_mem _ (Set.mem_range_self i)) hcombo

def point (c : ℝ) (b m : ℕ) : Space (Fin (b + 1)) := embedding (transformedPoint (closedPoint c b m))
def corral (c : ℝ) (b m : ℕ) : Set (Space (Fin (b + 1))) := embedding '' corralSet c b m

theorem point_mem_corral {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    point c b m ∈ convexHull ℝ (corral c b m) := by
  by_cases hterm : m = 2 ^ b
  · subst m
    change embedding (transformedPoint (closedPoint c b (2 ^ b))) ∈
      convexHull ℝ (embedding '' corralSet c b (2 ^ b))
    rw [closedPoint_terminal, transformedPoint_zero]
    change embedding.toAffineMap 0 ∈ convexHull ℝ (embedding.toAffineMap '' corralSet c b (2 ^ b))
    rw [← embedding.toAffineMap.image_convexHull]
    exact Set.mem_image_of_mem _ (by simpa using closedPoint_mem_corralSet hc (b := b) (m := 2 ^ b) le_rfl)
  · have hm' : m < 2 ^ b := by omega
    have h := transformed_convexHull (activeCorralVertices c b m) none
      (start_eq_ones c b) (activeWeights c b m) (activeWeights_pos hc hm')
      (activeWeights_sum c hm') (activeWeights_combination hc hm')
      (counter_projection_data hc hm).2
      (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc,
        (show (1 : ℝ) + 1 = 2 by norm_num)] using (corral_margin hc hm').2)
    simpa only [point, corral, corralSet, activeCorral_range c hm'] using h

/-- Every generated historical vertex satisfies the star optimality inequality. -/
theorem point_history_optimal {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    ∀ v ∈ embedding '' history (widths c b) m, ‖point c b m‖ ^ 2 ≤ inner ℝ v (point c b m) := by
  obtain ⟨hs, hη⟩ := counter_projection_data hc hm
  rintro v ⟨x, hx, rfl⟩
  change ‖embedding (transformedPoint (closedPoint c b m))‖ ^ 2 ≤
    inner ℝ (embedding x) (embedding (transformedPoint (closedPoint c b m)))
  rw [transformed_norm_sq hs hη, residual_transfer hs hη]
  exact mul_le_mul_of_nonneg_left (closedPoint_history_optimal_le hc hm x hx) (factor_pos hη).le

/-- The lower-at-equality star oracle compares each leaf price with the center. -/
def oracle (c : ℝ) (b : ℕ) (y : Space (Fin (b + 1))) : Space (Fin (b + 1)) :=
  embedding (vertex (widths c b) (Finset.univ.filter fun j => y (some j) ≤ y none))

theorem oracle_transformed {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    oracle c b (point c b m) = embedding (boxOracle c b (closedPoint c b m)) := by
  obtain ⟨hs, hη⟩ := counter_projection_data hc hm
  apply congrArg embedding
  apply congrArg (vertex (widths c b))
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change -transformedPoint (closedPoint c b m) j ≤ total (transformedPoint (closedPoint c b m)) ↔
    0 ≤ closedPoint c b m j
  have hprice := transformed_price hs hη j
  have hpos := factor_pos hη
  rw [neg_le_iff_add_nonneg]
  rw [add_comm (total (transformedPoint (closedPoint c b m))) _, hprice,
    mul_nonneg_iff_of_pos_left hpos]

/-- The star oracle returns exactly the box counter's entering supports. -/
theorem oracle_point {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    oracle c b (point c b m) = embedding (vertex (widths c b) (entering b m)) := by
  rw [oracle_transformed hc hm.le, closedPoint_oracle hc hm]

theorem point_improving {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    inner ℝ (oracle c b (point c b m)) (point c b m) < ‖point c b m‖ ^ 2 := by
  obtain ⟨hs, hη⟩ := counter_projection_data hc hm.le
  rw [oracle_transformed hc hm.le]
  change inner ℝ (embedding (boxOracle c b (closedPoint c b m)))
    (embedding (transformedPoint (closedPoint c b m))) < ‖embedding (transformedPoint (closedPoint c b m))‖ ^ 2
  rw [residual_transfer hs hη, transformed_norm_sq hs hη]
  exact mul_lt_mul_of_pos_left (closedPoint_improving hc hm) (factor_pos hη)

end
end SPLP.Star
