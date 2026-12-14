/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowStateGap
import SPLP.WindowMinorGrowth

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α]

theorem cube_inner (w : α → ℝ) (y : EuclideanSpace ℝ α) (S : Finset α) :
    inner ℝ (cubeVertex w S) y = inner ℝ (cubeVertex w ∅) y - ∑ i ∈ S, w i * y i := by
  simp [cubeVertex, PiLp.inner_apply, RCLike.inner_apply, sub_mul, Finset.sum_sub_distrib, mul_comm]

/-- All vertex minimizers of a positive-width box, including every tie choice. -/
theorem cube_optimal_iff (w : α → ℝ) (hw : ∀ i, 0 < w i) (y : EuclideanSpace ℝ α) (S : Finset α) :
    (∀ T, inner ℝ (cubeVertex w S) y ≤ inner ℝ (cubeVertex w T) y) ↔
      (∀ i ∈ S, 0 ≤ y i) ∧ (∀ i ∉ S, y i ≤ 0) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h (S.erase i)
      rw [cube_inner w y S, cube_inner w y (S.erase i)] at hh
      have hs := Finset.sum_erase_add S (fun j => w j * y j) hi
      have hp : 0 ≤ w i * y i := by linarith
      by_contra hn
      have := mul_neg_of_pos_of_neg (hw i) (lt_of_not_ge hn)
      linarith
    · intro i hi
      have hh := h (insert i S)
      rw [cube_inner w y S, cube_inner w y (insert i S), Finset.sum_insert hi] at hh
      have hp : w i * y i ≤ 0 := by linarith
      by_contra hn
      have := mul_pos (hw i) (lt_of_not_ge hn)
      linarith
  · rintro ⟨hS, hN⟩ T
    simp only [cubeVertex, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.ofLp_toLp]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ S <;> by_cases ht : i ∈ T
    · simp [hi, ht]
    · simp only [hi, ht, if_true, if_false, sub_zero]
      have hp := mul_nonneg (hw i).le (hS i hi)
      nlinarith only [hp]
    · simp only [hi, ht, if_true, if_false, sub_zero]
      have hp := mul_nonpos_of_nonneg_of_nonpos (hw i).le (hN i hi)
      nlinarith only [hp]
    · simp [hi, ht]

def enteringSupport {π κ : Type} [Fintype π] (W : Finset κ) : Finset (π ⊕ κ) :=
  Finset.univ.disjSum W

theorem cube_entering {π κ : Type} [Fintype π] [LinearOrder κ] (d : π → ℝ) (e : κ → ℝ) (W : Finset κ) :
    cubeVertex (Sum.elim d e) (enteringSupport W) = anchor - enteringColumn d e W := by
  ext i
  cases i <;> simp [cubeVertex, enteringSupport, anchor, enteringColumn]

end
end SPLP.Window
