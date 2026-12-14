/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowIncidence

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π κ : Type} [Fintype π] [Fintype κ] [LinearOrder κ]

def anchor : EuclideanSpace ℝ (π ⊕ κ) := WithLp.toLp 2 (fun _ => 1)

/-- All prefix coordinates occur in every non-anchor support. -/
def column (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (j : κ) : EuclideanSpace ℝ (π ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim d (fun r => if r ∈ F.row j then e r else 0))

def vertices (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) : Option κ → EuclideanSpace ℝ (π ⊕ κ) :=
  Residual.vertices anchor (column d e F)

theorem column_independent (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) :
    LinearIndependent ℝ (column d e F) := by
  have h : LinearIndependent ℝ (fun j => Sum.elim d (fun r => if r ∈ F.row j then e r else 0)) := by
    apply Counter.linearIndependent_of_triangular Sum.inr
    · intro j
      simpa [F.diagonal] using he j
    · intro i j hij
      have hn : j ∉ F.row i := fun h => (not_le_of_gt hij) (F.lower i j h)
      simp [hn]
  let L := (WithLp.linearEquiv 2 ℝ ((π ⊕ κ) → ℝ)).symm
  exact h.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)

theorem vertices_independent (d : π → ℝ) {e : κ → ℝ} (he : ∀ r, e r ≠ 0) (F : Rows κ) :
    AffineIndependent ℝ (vertices d e F) :=
  Residual.vertices_affineIndependent _ (column_independent d he F)

theorem residual_prefix (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (a : κ → ℝ) (r : π) :
    Residual.point anchor (column d e F) a (Sum.inl r) = 1 - d r * ∑ j, a j := by
  simp [Residual.point, anchor, column, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.mul_sum, mul_comm]

theorem residual_window (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (a : κ → ℝ) (r : κ) :
    Residual.point anchor (column d e F) a (Sum.inr r) =
      1 - e r * ∑ j, if r ∈ F.row j then a j else 0 := by
  simp [Residual.point, anchor, column, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.mul_sum, mul_ite, ite_mul, mul_comm]

theorem column_inner (d : π → ℝ) (e : κ → ℝ) (F : Rows κ)
    (y : EuclideanSpace ℝ (π ⊕ κ)) (j : κ) :
    inner ℝ (column d e F j) y =
      (∑ r, d r * y (Sum.inl r)) + ∑ r ∈ F.row j, e r * y (Sum.inr r) := by
  simp [column, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_sum_type, mul_comm]

end
end SPLP.Window
