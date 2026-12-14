/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPositiveCorrals
import SPLP.AnchorMajor

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Literal vertices of the full box, including coordinates not in the
current maintained window supports. -/
def cubeVertex {α : Type} (w : α → ℝ) (S : Finset α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun i => 1 - if i ∈ S then w i else 0)

theorem cube_singleton_inner {α : Type} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (y : EuclideanSpace ℝ α) (i : α) :
    inner ℝ (cubeVertex w {i}) y = inner ℝ (cubeVertex w ∅) y - w i * y i := by
  simp [cubeVertex, PiLp.inner_apply, RCLike.inner_apply, sub_mul,
    Finset.sum_sub_distrib, mul_comm]

/-- At any nonterminal window state, every vertex linopt has a large
gap. Only one competing box vertex is needed; no E2 bound is used. The
factor two is the exact matching-lift inner-product factor. -/
theorem exponential_oracle_gap {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n)}
    (ho : IsVertexLinopt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) o) :
    c + 1 < 2 * (‖point (prefixWidths c q) (windowWidths c q n) F‖ ^ 2 -
      inner ℝ (o (point (prefixWidths c q) (windowWidths c q n) F))
        (point (prefixWidths c q) (windowWidths c q n) F)) := by
  let y := point (prefixWidths c q) (windowWidths c q n) F
  let i : Fin q := ⟨0, hq⟩
  have hstat : ‖y‖ ^ 2 = inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) ∅) y := by
    have hs := Residual.point_stationarity anchor
      (column (prefixWidths c q) (windowWidths c q n) F)
      (coefficients (prefixWidths c q) (windowWidths c q n) F)
      (normal _ (exponential_separated hc q n).window_ne F)
    simpa only [y, point, cubeVertex, Finset.notMem_empty, if_false, sub_zero, anchor] using hs
  have hcost := (ho y).2 {Sum.inl i}
  rw [cube_singleton_inner, ← hstat] at hcost
  have hwidth : Sum.elim (prefixWidths c q) (windowWidths c q n) (Sum.inl i) = c + 1 := by
    simp [prefixWidths, Counter.width, i, add_comm]
  rw [hwidth] at hcost
  have hy : (19 / 30 : ℝ) ≤ y (Sum.inl i) := exponential_prefix_positive hc q n F i
  have hprod := mul_le_mul_of_nonneg_left hy (show 0 ≤ c + 1 by linarith)
  change c + 1 < 2 * (‖y‖ ^ 2 - inner ℝ (o y) y)
  nlinarith only [hcost, hprod, hc]

/-- The box squared norm is half the squared norm after the matching lift. -/
theorem exponential_objective_gap {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) :
    (1 / 4 : ℝ) < ‖point (prefixWidths c q) (windowWidths c q n) F‖ ^ 2 := by
  let y := point (prefixWidths c q) (windowWidths c q n) F
  let i : Fin q := ⟨0, hq⟩
  have hy : (19 / 30 : ℝ) ≤ y (Sum.inl i) := exponential_prefix_positive hc q n F i
  have hs : (y (Sum.inl i)) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ _)
  change (1 / 4 : ℝ) < ‖y‖ ^ 2
  nlinarith only [hy, hs]

theorem exponential_terminal_gap {c : ℝ} (hc : 10 ≤ c) (n : ℕ) (F : Rows (Fin n))
    (o : EuclideanSpace ℝ (Fin 0 ⊕ Fin n) → EuclideanSpace ℝ (Fin 0 ⊕ Fin n)) :
    ‖point (prefixWidths c 0) (windowWidths c 0 n) F‖ ^ 2 -
      inner ℝ (o (point (prefixWidths c 0) (windowWidths c 0 n) F))
        (point (prefixWidths c 0) (windowWidths c 0 n) F) = 0 := by
  rw [exponential_terminal hc]
  simp

end
end SPLP.Window
