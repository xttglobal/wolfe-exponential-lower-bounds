/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Convex optimality and retention transfer used for full correction.
The counter's history inequalities and corral membership are proved separately.
-/
namespace SPLP
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every linear history inequality extends to its convex hull. -/
theorem history_inner_ge {H : Set E} {y : E}
    (hH : ∀ v ∈ H, ‖y‖ ^ 2 ≤ (inner ℝ (v) (y))) :
    ∀ v ∈ convexHull ℝ H, ‖y‖ ^ 2 ≤ (inner ℝ (v) (y)) := by
  apply convexHull_min hH
  intro x hx z hz a b ha hb hab
  change ‖y‖ ^ 2 ≤ (inner ℝ (a • x + b • z) (y))
  simp only [inner_add_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hz hb]

/-- Squared-distance remainder in the history optimality certificate. -/
theorem norm_sq_add_distance_le {y v : E} (h : ‖y‖ ^ 2 ≤ (inner ℝ (v) (y))) :
    ‖y‖ ^ 2 + ‖v - y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real]
  linarith

/-- The certificate gives uniqueness, not merely stationarity. -/
theorem eq_of_history_and_norm_le {H : Set E} {y v : E}
    (hH : ∀ w ∈ H, ‖y‖ ^ 2 ≤ (inner ℝ (w) (y)))
    (hv : v ∈ convexHull ℝ H) (h : ‖v‖ ≤ ‖y‖) : v = y := by
  have hsq := norm_sq_add_distance_le (history_inner_ge hH v hv)
  have heq : ‖v - y‖ = 0 := by
    nlinarith [norm_nonneg (v - y), norm_nonneg v, norm_nonneg y]
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

/-- The same point uniquely minimizes every hull between the corral and history.
This is the convex step of the retention theorem, with the two geometric inputs explicit. -/
theorem sandwiched_retention {C S H : Set E} {y : E}
    (hCS : C ⊆ S) (hSH : S ⊆ H)
    (hy : y ∈ convexHull ℝ C)
    (hH : ∀ v ∈ H, ‖y‖ ^ 2 ≤ (inner ℝ (v) (y))) :
    y ∈ convexHull ℝ S ∧
    (∀ v ∈ convexHull ℝ S, ‖y‖ ≤ ‖v‖) ∧
    (∀ v ∈ convexHull ℝ S, ‖v‖ ≤ ‖y‖ → v = y) := by
  refine ⟨convexHull_mono hCS hy, ?_, ?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le
      (history_inner_ge hH v (convexHull_mono hSH hv))
    nlinarith [sq_nonneg ‖v - y‖, norm_nonneg y, norm_nonneg v]
  · intro v hv h
    exact eq_of_history_and_norm_le hH (convexHull_mono hSH hv) h

/-- An improving oracle vertex cannot already belong to the retained history. -/
theorem improving_vertex_new {H : Set E} {y v : E}
    (hH : ∀ w ∈ H, ‖y‖ ^ 2 ≤ (inner ℝ (w) (y)))
    (hv : (inner ℝ (v) (y)) < ‖y‖ ^ 2) : v ∉ H := by
  intro hmem
  exact (not_lt_of_ge (hH v hmem)) hv

end SPLP
