/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NegativePairCorral

namespace SPLP.NegativePair
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem left_price {x y : E} (h : inner ℝ x y<0) :
    inner ℝ x (point x y)=‖point x y‖^2 := by
  calc
    _=theta x y*inner ℝ x (point x y)+(1-theta x y)*inner ℝ y (point x y) := by
      rw [← stationary h]
      ring
    _=inner ℝ (point x y) (point x y) := by
      conv_rhs => lhs; rw [point]
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    _=‖point x y‖^2 := real_inner_self_eq_norm_sq _

theorem right_price {x y : E} (h : inner ℝ x y<0) :
    inner ℝ y (point x y)=‖point x y‖^2 := (stationary h).symm.trans (left_price h)

theorem point_mem_convexHull {x y : E} (h : inner ℝ x y<0) {S : Set E}
    (hx : x∈S) (hy : y∈S) : point x y∈convexHull ℝ S :=
  (convex_convexHull ℝ S) (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hy)
    (theta_bounds h).1.le (sub_pos.mpr (theta_bounds h).2).le (by ring)

end
end SPLP.NegativePair
