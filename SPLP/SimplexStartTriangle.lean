/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSPrefix

namespace SPLP.Simplex
noncomputable section

def startTriangleDenominator (j : ℕ) : ℝ := 25*a j+136*(height (j+1))^2+36

def startTriangleBeta (k : ℕ) (j : Fin k) : ℝ :=
  -24*(startScale k j*(1+(height (j.val+1))^2)-1)/(startScale k j*startTriangleDenominator j.val)

def startTriangleWeights (k : ℕ) (j : Fin k) : Fin 3 → ℝ :=
  ![startTriangleBeta k j,1/2-(13/16:ℝ)*startTriangleBeta k j,1/2-(3/16:ℝ)*startTriangleBeta k j]

theorem startTriangleDenominator_pos (j : ℕ) : 0<startTriangleDenominator j := by
  unfold startTriangleDenominator
  have h := a_pos j
  positivity

theorem startTriangleBeta_equation (k : ℕ) (j : Fin k) :
    startScale k j*startTriangleDenominator j.val*startTriangleBeta k j=
      -24*(startScale k j*(1+(height (j.val+1))^2)-1) := by
  exact mul_div_cancel₀ _ (mul_pos (by linarith [startScale_gt_two k j]) (startTriangleDenominator_pos j.val)).ne'

theorem startTriangleBeta_neg (k : ℕ) (j : Fin k) : startTriangleBeta k j<0 := by
  have hK := startScale_gt_two k j
  have hH := mul_nonneg (by linarith : 0≤startScale k j) (sq_nonneg (height (j.val+1)))
  exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos (by linarith) (startTriangleDenominator_pos j.val))

theorem startTriangleWeights_sum (k : ℕ) (j : Fin k) : ∑ i,startTriangleWeights k j i=1 := by
  simp only [startTriangleWeights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

theorem startTriangleWeights_signs (k : ℕ) (j : Fin k) :
    startTriangleWeights k j 0<0 ∧ 0<startTriangleWeights k j 1 ∧ 0<startTriangleWeights k j 2 := by
  have h := startTriangleBeta_neg k j
  change startTriangleBeta k j<0 ∧ 0<1/2-(13/16:ℝ)*startTriangleBeta k j ∧
    0<1/2-(3/16:ℝ)*startTriangleBeta k j
  exact ⟨h,by linarith,by linarith⟩

theorem start_p_r_inner (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 0) (startVertex k j 1)=
      (5/2:ℝ)*(startScale k j)^2*(1+(height (j.val+1))^2+4*(oscillation (j.val+1))^2)-
      (7/2:ℝ)*startScale k j+1 := by
  rw [startVertex,startVertex,wolfe_nonanchor_inner,startScale_p,vertices_p,vertices_r,
    real_inner_comm (r j) (p j),r_inner_p_same]
  change (5/2:ℝ)*startScale k j*startScale k j*_-(5/2:ℝ)*startScale k j-startScale k j+1=_
  ring

theorem start_r_s_inner (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1) (startVertex k j 2)=
      (startScale k j)^2*(1+(height (j.val+1))^2-16*(oscillation (j.val+1))^2)-2*startScale k j+1 := by
  rw [startVertex,startVertex,wolfe_nonanchor_inner,startScale_s,vertices_r,vertices_s,r_inner_s_same]
  change startScale k j*startScale k j*_-startScale k j-startScale k j+1=_
  ring

/-- The full unanchored p/r/s affine projection has exactly one negative
coefficient: p. This verifies the printed elimination calculation directly. -/
theorem start_triangle_projection (k : ℕ) (j : Fin k) :
    AffineProjectionOn (startVertex k j) Finset.univ (startTriangleWeights k j) ∧
    (∀ x∈affineSpan ℝ (Set.range (startVertex k j)),
      ‖x‖≤‖∑ i,startTriangleWeights k j i • startVertex k j i‖ →
      x=∑ i,startTriangleWeights k j i • startVertex k j i) := by
  apply Reset.affine_projection_of_stationarity _ _ (startTriangleWeights_sum k j)
    (inner ℝ (startVertex k j 2) (∑ i,startTriangleWeights k j i • startVertex k j i))
  intro i
  have hp := start_p_r_inner k j
  have hs := start_p_s_inner k j
  have hrs := start_r_s_inner k j
  have hpr : inner ℝ (startVertex k j 1) (startVertex k j 0)=_ :=
    (real_inner_comm _ _).trans hp
  have hps : inner ℝ (startVertex k j 2) (startVertex k j 0)=_ :=
    (real_inner_comm _ _).trans hs
  have hsr : inner ℝ (startVertex k j 2) (startVertex k j 1)=_ :=
    (real_inner_comm _ _).trans hrs
  have hb := startTriangleBeta_equation k j
  unfold startTriangleDenominator at hb
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_three,startTriangleWeights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,start_pair_norms,start_p_norm_sq,start_s_norm_sq,hp,hs,hrs,hpr,hps,hsr]
  · linear_combination (startScale k j/16)*hb
  · ring

end
end SPLP.Simplex
