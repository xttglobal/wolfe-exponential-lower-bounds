/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowInsertionData

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π κ : Type} [Fintype π] [Fintype κ] [LinearOrder κ]

theorem entering_column_inner (d : π → ℝ) (e : κ → ℝ) (W : Finset κ)
    (y : EuclideanSpace ℝ (π ⊕ κ)) :
    inner ℝ (enteringColumn d e W) y =
      (∑ r, d r * y (Sum.inl r)) + ∑ r ∈ W, e r * y (Sum.inr r) := by
  simp [enteringColumn, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type, mul_comm]

theorem entering_column_old_point (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) :
    inner ℝ (enteringColumn d e W) (point d e F) = scale d e F * (1 - gammaSum F W) := by
  rw [entering_column_inner, prefix_stationarity]
  have hs : (∑ r ∈ W, e r * point d e F (Sum.inr r)) = -scale d e F * gammaSum F W := by
    unfold gammaSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [point_window d he]
    field_simp [he r]
  rw [hs]
  ring

theorem enlarged_prefix_stationarity (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ)
    (hQ : prefixSq d ≠ 0) (hW : gammaSum F W ≠ 1) :
    ∑ r, d r * enlargedPoint d e F W (Sum.inl r) = 0 := by
  simp only [enlarged_point_prefix d e F W hW, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hs : (∑ r, d r * (d r * prefixRatio d)) = prefixSq d * prefixRatio d := by
    unfold prefixSq
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hs]
  change prefixSum d - prefixSq d * (prefixSum d / prefixSq d) = 0
  field_simp [hQ]
  <;> ring

theorem enlarged_normal (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) (hQ : prefixSq d ≠ 0) (hW : gammaSum F W ≠ 1)
    (i : Option κ) : inner ℝ (enlargedColumns d e F W i) (enlargedPoint d e F W) = 0 := by
  cases i with
  | none =>
    change inner ℝ (enteringColumn d e W) (enlargedPoint d e F W) = 0
    rw [entering_column_inner, enlarged_prefix_stationarity d e F W hQ hW]
    simp [enlarged_point_window d he]
  | some j =>
    change inner ℝ (column d e F j) (enlargedPoint d e F W) = 0
    rw [column_inner, enlarged_prefix_stationarity d e F W hQ hW]
    simp [enlarged_point_window d he]

/-- The insertion formulas give the unique actual affine-hull minimum. -/
theorem enlarged_affine_minimum (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) (hQ : prefixSq d ≠ 0) (hW : gammaSum F W ≠ 1) :
    enlargedPoint d e F W ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)), ‖enlargedPoint d e F W‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)),
      ‖v‖ ≤ ‖enlargedPoint d e F W‖ → v = enlargedPoint d e F W) :=
  Residual.affine_minimum _ _ _ (enlarged_normal d he F W hQ hW)

theorem entering_column_notMem_span (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) (hs : 0 < scale d e F) (hW : gammaSum F W < 1) :
    enteringColumn d e W ∉ Submodule.span ℝ (Set.range (column d e F)) := by
  intro hspan
  have hz : inner ℝ (enteringColumn d e W) (point d e F) = 0 := by
    apply Submodule.span_induction (p := fun v _ => inner ℝ v (point d e F) = 0) ?_ ?_ ?_ ?_ hspan
    · rintro v ⟨j, rfl⟩
      exact normal d he F j
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_left, hx, hy]
    · intro a x _ hx
      simp [real_inner_smul_left, hx]
  rw [entering_column_old_point d he] at hz
  exact (mul_pos hs (sub_pos.mpr hW)).ne' hz

theorem enlarged_independent (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0)
    (F : Rows κ) (W : Finset κ) (hs : 0 < scale d e F) (hW : gammaSum F W < 1) :
    AffineIndependent ℝ (enlargedFamily d e F W) := by
  have hi := (column_independent d he F).option (entering_column_notMem_span d he F W hs hW)
  have hid : enlargedColumns d e F W =
      (fun o => Option.casesOn' o (enteringColumn d e W) (column d e F)) := by
    funext o
    cases o <;> rfl
  have hi' : LinearIndependent ℝ (enlargedColumns d e F W) := by
    rw [hid]
    exact hi
  exact Residual.vertices_affineIndependent anchor hi'

end
end SPLP.Window
