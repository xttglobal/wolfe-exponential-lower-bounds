/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGeometry

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π κ : Type} [Fintype π] [Fintype κ] [LinearOrder κ]

def prefixSum (d : π → ℝ) : ℝ := ∑ r, d r
def prefixSq (d : π → ℝ) : ℝ := ∑ r, (d r) ^ 2
def momentOne (e : κ → ℝ) (F : Rows κ) : ℝ := ∑ r, F.gamma r / e r
def momentTwo (e : κ → ℝ) (F : Rows κ) : ℝ := ∑ r, (F.gamma r / e r) ^ 2
def scale (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) : ℝ :=
  (prefixSum d - prefixSq d * momentOne e F) / (1 + prefixSq d * momentTwo e F)
def mass (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) : ℝ :=
  momentOne e F + scale d e F * momentTwo e F
def target (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (r : κ) : ℝ :=
  (1 + scale d e F * F.gamma r / e r) / e r
def coefficients (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) : κ → ℝ := F.solve (target d e F)
def point (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) : EuclideanSpace ℝ (π ⊕ κ) :=
  Residual.point anchor (column d e F) (coefficients d e F)

theorem denominator_pos (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) :
    0 < 1 + prefixSq d * momentTwo e F := by
  have hQ : 0 ≤ prefixSq d := Finset.sum_nonneg (fun r _ => sq_nonneg (d r))
  have hE : 0 ≤ momentTwo e F := Finset.sum_nonneg (fun r _ => sq_nonneg (F.gamma r / e r))
  positivity

theorem coefficients_sum (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) :
    ∑ j, coefficients d e F j = mass d e F := by
  rw [coefficients, F.solve_sum]
  unfold mass momentOne momentTwo
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  dsimp [target]
  ring

theorem mass_identity (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) :
    prefixSum d - prefixSq d * mass d e F = scale d e F := by
  have hs : scale d e F * (1 + prefixSq d * momentTwo e F) =
      prefixSum d - prefixSq d * momentOne e F :=
    div_mul_cancel₀ _ (denominator_pos d e F).ne'
  unfold mass
  nlinarith [hs]

theorem point_prefix (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (r : π) :
    point d e F (Sum.inl r) = 1 - d r * mass d e F := by
  rw [point, residual_prefix, coefficients_sum]

theorem point_window (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) (r : κ) :
    point d e F (Sum.inr r) = -scale d e F * F.gamma r / e r := by
  rw [point, residual_window, coefficients, F.solve_column]
  dsimp [target]
  field_simp [he r] <;> ring

theorem prefix_stationarity (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) :
    ∑ r, d r * point d e F (Sum.inl r) = scale d e F := by
  simp only [point_prefix, mul_sub, mul_one, Finset.sum_sub_distrib]
  have heq : (∑ r, d r * (d r * mass d e F)) = prefixSq d * mass d e F := by
    unfold prefixSq
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [heq]
  exact mass_identity d e F

theorem normal (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) (j : κ) :
    inner ℝ (column d e F j) (point d e F) = 0 := by
  rw [column_inner, prefix_stationarity]
  have hs : (∑ r ∈ F.row j, e r * point d e F (Sum.inr r)) = -scale d e F := by
    calc
      _ = ∑ r ∈ F.row j, -scale d e F * F.gamma r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [point_window d he]
        field_simp [he r]
      _ = -scale d e F * ∑ r ∈ F.row j, F.gamma r := (Finset.mul_sum ..).symm
      _ = _ := by rw [F.gamma_row, mul_one]
  rw [hs]
  ring

/-- The closed formula is the unique actual affine-hull minimum, not a
conditional certificate for a supplied projection. -/
theorem affine_minimum (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) :
    point d e F ∈ affineSpan ℝ (Set.range (vertices d e F)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (vertices d e F)), ‖point d e F‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (vertices d e F)),
      ‖v‖ ≤ ‖point d e F‖ → v = point d e F) :=
  Residual.affine_minimum _ _ _ (normal d he F)

theorem corral_iff (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) :
    IsCorralAt (Set.range (vertices d e F)) (point d e F) ↔
      (∀ j, 0 < coefficients d e F j) ∧ mass d e F < 1 := by
  unfold vertices point
  rw [Residual.corral_iff _ (column_independent d he F) _ (normal d he F)]
  constructor
  · intro h
    refine ⟨fun j => h (some j), ?_⟩
    have h0 := h none
    change 0 < 1 - ∑ j, coefficients d e F j at h0
    rw [coefficients_sum] at h0
    linarith
  · rintro ⟨h, hm⟩ (j | j)
    · change 0 < 1 - ∑ j, coefficients d e F j
      rw [coefficients_sum]
      linarith
    · exact h j

end
end SPLP.Window
