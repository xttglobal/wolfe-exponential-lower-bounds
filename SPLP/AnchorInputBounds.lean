/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorOracle
import SPLP.InputMinors

namespace SPLP.Anchor
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Cramer's bound applies to every scaled subset projection, including
the empty support, with the exact real height and minimum weight used in
the manuscript's radius. -/
theorem scaled_projection_bound (V : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    {D : ℕ} {H ωmin : ℝ} (hD : 0 < D) (hH : 1 ≤ H)
    (hp : LinearIndependent ℝ V)
    (hint : ∃ M : Matrix ι κ ℤ, ∃ t : ι → ℤ,
      (∀ i j, |(M i j : ℝ)| ≤ H ∧ (M i j : ℝ) = (D : ℝ) * V j i) ∧
      (∀ i, |(t i : ℝ)| ≤ H ∧ (t i : ℝ) = (D : ℝ) * b i))
    (ω : κ → ℝ) (hminpos : 0 < ωmin) (hmin : ∀ i, ωmin ≤ ω i)
    (A : Finset κ) (z : κ → ℝ)
    (hz : LeastSquaresProjectionOn (Diagonal.columns ω V) b A z) :
    ∀ i ∈ A, |z i| ≤
      ((Fintype.card κ).factorial * (Fintype.card ι * H^2)^Fintype.card κ : ℝ) / ωmin := by
  have hω (i : κ) : 0 < ω i := hminpos.trans_le (hmin i)
  have hu := Diagonal.projection_scaled (fun i => inv_pos.mpr (hω i)) hz
  rw [Diagonal.columns_inverse ω hω V] at hu
  have hweights : Diagonal.weights (fun i => (ω i)⁻¹) z = fun i => ω i * z i := by
    funext i
    simp [Diagonal.weights, mul_comm]
  rw [hweights] at hu
  intro i hi
  have hbound := (Encoding.input_minor_bounds_real V b hD hH hp hint A ⟨i,hi⟩
    (fun j : A => ω j.val * z j.val) hu.restrict).2.1 ⟨i,hi⟩
  rw [abs_mul, abs_of_pos (hω i)] at hbound
  apply (le_div_iff₀ hminpos).mpr
  calc
    _ = ωmin * |z i| := mul_comm _ _
    _ ≤ ω i * |z i| := mul_le_mul_of_nonneg_right (hmin i) (abs_nonneg _)
    _ ≤ _ := hbound

end
end SPLP.Anchor
