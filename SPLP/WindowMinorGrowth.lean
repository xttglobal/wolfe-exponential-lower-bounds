/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMinorReplace

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

theorem insertion_warm_sum (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) :
    ∑ i, insertionWarmWeights d e F i = 1 := by
  simp only [Fintype.sum_option, insertionWarmWeights, coefficients_sum]
  ring

theorem insertion_warm_combination (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n))
    (W : Finset (Fin n)) : weightedPoint (enlargedFamily d e F W) Finset.univ
      (insertionWarmWeights d e F) = point d e F := by
  have he : weightedPoint (enlargedFamily d e F W) Finset.univ (insertionWarmWeights d e F) =
      ∑ i, Residual.weights (coefficients d e F) i • Residual.vertices anchor (column d e F) i := by
    simp [weightedPoint, Fintype.sum_option, insertionWarmWeights, enlargedFamily, Residual.vertices,
      Residual.weights, enlargedColumns, coefficients_sum]
  rw [he, Residual.weights_combination]
  rfl

namespace SeparatedWidths
variable {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ} (h : SeparatedWidths d e a ρ)
include h

theorem insertion_warm_nonneg (F : Rows (Fin n)) (i : Option (Option (Fin n))) :
    0 ≤ insertionWarmWeights d e F i := by
  rcases i with _ | (_ | j)
  · exact (sub_pos.mpr (h.mass_lt_one F)).le
  · exact le_rfl
  · exact (h.coefficients_pos F j).le

theorem insertion_empty_weights_pos (F : Rows (Fin n)) (hQ : 0 < prefixSq d)
    (hratio : prefixRatio d < 1) (i : Option (Option (Fin n))) :
    0 < insertionProjectedWeights d e F ∅ i := by
  rcases i with _ | (_ | j)
  · rw [insertion_projected_anchor d e F ∅ (by simp [gammaSum])]
    exact sub_pos.mpr hratio
  · exact h.enteringWeight_positive F ∅ hQ (by simp [gammaSum])
  · have hp := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 31 / 40) h.a_pos)
        (pow_pos h.rho_pos _)).trans_le (h.reciprocal_solve_lower F j)
    change 0 < F.solve (fun r => (e r)⁻¹ - enteringWeight d e F ∅ * indicator ∅ r) j
    simpa only [indicator, Finset.notMem_empty, if_false, mul_zero, sub_zero] using hp

end SeparatedWidths

/-- Empty window support is a deletion-free one-projection correction, for
every legal projection choice. Coordinate transport to the enlarged window
is a separate invariant obligation. -/
theorem exponential_minor_grow {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    let p := enlargedFamily d e F ∅
    let w := insertionWarmWeights d e F
    let y := enlargedPoint d e F ∅
    (∃ u, MinorCorrection p Finset.univ w Finset.univ u 1 ∧ weightedPoint p Finset.univ u = y) ∧
    (∀ B u k, MinorCorrection p Finset.univ w B u k →
      B = Finset.univ ∧ k = 1 ∧ weightedPoint p B u = y) := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  have h := exponential_separated hc q n
  have hQ := exponential_prefixSq_pos hc hq
  have hs := exponential_scale_pos hc hq n F
  have hW : gammaSum F ∅ < 1 := by simp [gammaSum]
  have hp := enlarged_independent d h.window_ne F ∅ hs hW
  have hproj := insertion_projected_projection d h.window_ne F ∅ hQ.ne' hW.ne
  have hpos := h.insertion_empty_weights_pos F hQ (exponential_prefixRatio_lt_one hc hq)
  have hpoint : weightedPoint (enlargedFamily d e F ∅) Finset.univ
      (insertionProjectedWeights d e F ∅) = enlargedPoint d e F ∅ := by
    exact Residual.weights_combination _ _ _
  have hc' : IsCorralAt (maintainedSet (enlargedFamily d e F ∅) Finset.univ)
      (enlargedPoint d e F ∅) := by
    rw [maintainedSet_univ]
    exact ⟨Option (Option (Fin n)), inferInstance, enlargedFamily d e F ∅,
      insertionProjectedWeights d e F ∅, rfl, hp, hpos,
      Residual.weights_sum _, hpoint, enlarged_affine_minimum d h.window_ne F ∅ hQ.ne' hW.ne⟩
  exact minorCorrection_at_corral hp hc' (insertionWarmWeights d e F)

end
end SPLP.Window
