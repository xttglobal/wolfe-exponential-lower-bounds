/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowInsertionGeometry
import SPLP.WindowErrorBounds

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- The insertion coefficient is strictly positive for every eligible window set. -/
theorem exponential_enteringWeight_pos {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0) :
    0 < enteringWeight (prefixWidths c q) (windowWidths c q n) F W := by
  let h := exponential_separated hc q n
  have hQ : 0 < prefixSq (prefixWidths c q) := by
    rw [prefixSq_widths]
    exact Counter.prefixWidthSq_pos (by linarith) hq
  have hn := h.insertion_numerator_lower F hQ
  have hp : 0 < (3 / 8 : ℝ) * widthScale c q / c⁻¹ :=
    div_pos (mul_pos (by norm_num) h.a_pos) h.rho_pos
  exact div_pos (hp.trans_le hn) (by linarith)

/-- No numerical or projection certificate is assumed: only the literal
width parameter, a nonempty prefix, the triangular rows and eligibility. -/
theorem exponential_enlarged_projection {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    AffineIndependent ℝ (enlargedFamily d e F W) ∧
    enlargedPoint d e F W ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)), ‖enlargedPoint d e F W‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (enlargedFamily d e F W)),
      ‖v‖ ≤ ‖enlargedPoint d e F W‖ → v = enlargedPoint d e F W) := by
  let h := exponential_separated hc q n
  have hQ : prefixSq (prefixWidths c q) ≠ 0 := by
    rw [prefixSq_widths]
    exact (Counter.prefixWidthSq_pos (by linarith : 0 ≤ c) hq).ne'
  exact ⟨enlarged_independent _ h.window_ne F W (exponential_scale_pos hc hq n F) (by linarith),
    enlarged_affine_minimum _ h.window_ne F W hQ (by linarith)⟩

end
end SPLP.Window
