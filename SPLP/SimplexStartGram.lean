/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartIsolation

namespace SPLP.Simplex
noncomputable section

theorem r_inner_p_same {k : ℕ} (j : Fin k) :
    inner ℝ (r j) (p j) = (height (j.val+1))^2+4*(oscillation (j.val+1))^2 := by
  simp [r,p,inner_add_left,EuclideanSpace.inner_single_left,prefixOptimum]
  ring

theorem s_inner_p_same {k : ℕ} (j : Fin k) :
    inner ℝ (s j) (p j) = (height (j.val+1))^2-4*(oscillation (j.val+1))^2 := by
  simp [s,p,inner_sub_left,EuclideanSpace.inner_single_left,prefixOptimum]
  ring

theorem r_inner_s_same {k : ℕ} (j : Fin k) :
    inner ℝ (r j) (s j) = (height (j.val+1))^2-16*(oscillation (j.val+1))^2 := by
  simpa [terminalVertex,terminalMap,sub_eq_add_neg] using terminal_inner_same j false true

theorem start_height_sq_le_one (j : ℕ) : (height j)^2 ≤ 1 := by
  have hp := height_pos j
  have hh : height j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))
  nlinarith

def startVertex (k : ℕ) (j : Fin k) (t : Fin 3) := wolfeVertices k (some (some (j,t)))
def startScale (k : ℕ) (j : Fin k) : ℝ := anchorRadius k*nnlsWeight k (some (j,1))

theorem startScale_gt_two (k : ℕ) (j : Fin k) : 2 < startScale k j :=
  anchorRadius_weight_gt_two k _

theorem startScale_p (k : ℕ) (j : Fin k) :
    anchorRadius k*nnlsWeight k (some (j,0)) = (5/2:ℝ)*startScale k j := by
  simp only [startScale,nnlsWeight_p,nnlsWeight_r]
  ring

theorem startScale_s (k : ℕ) (j : Fin k) :
    anchorRadius k*nnlsWeight k (some (j,2)) = startScale k j := by
  simp only [startScale,nnlsWeight_r,nnlsWeight_s]

theorem start_s_p_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 2-wolfeVertices k none) (startVertex k j 0) =
      startScale k j*((5/2:ℝ)*startScale k j*(1+(height (j.val+1))^2-4*(oscillation (j.val+1))^2)-1) := by
  rw [startVertex,startVertex,wolfe_relative_inner,startScale_s,startScale_p,vertices_s,vertices_p,s_inner_p_same]
  simp only [startScale]
  ring

theorem start_r_p_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1-wolfeVertices k none) (startVertex k j 0) =
      startScale k j*((5/2:ℝ)*startScale k j*(1+(height (j.val+1))^2+4*(oscillation (j.val+1))^2)-1) := by
  rw [startVertex,startVertex,wolfe_relative_inner,startScale_p,vertices_r,vertices_p,r_inner_p_same]
  simp only [startScale]
  ring

theorem start_s_r_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 2-wolfeVertices k none) (startVertex k j 1) =
      startScale k j*(startScale k j*(1+(height (j.val+1))^2-16*(oscillation (j.val+1))^2)-1) := by
  rw [startVertex,startVertex,wolfe_relative_inner,startScale_s,vertices_s,vertices_r,real_inner_comm (r j) (s j),r_inner_s_same]
  simp only [startScale]
  ring

theorem start_p_r_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 0-wolfeVertices k none) (startVertex k j 1) =
      (5/2:ℝ)*startScale k j*(startScale k j*(1+(height (j.val+1))^2+4*(oscillation (j.val+1))^2)-1) := by
  rw [startVertex,startVertex,wolfe_relative_inner,startScale_p,vertices_p,vertices_r,real_inner_comm (r j) (p j),r_inner_p_same]
  simp only [startScale]
  ring

theorem start_r_s_price (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1-wolfeVertices k none) (startVertex k j 2) =
      startScale k j*(startScale k j*(1+(height (j.val+1))^2-16*(oscillation (j.val+1))^2)-1) := by
  rw [startVertex,startVertex,wolfe_relative_inner,startScale_s,vertices_r,vertices_s,r_inner_s_same]
  simp only [startScale]
  ring

theorem start_r_minus_p_at_s (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 1-startVertex k j 0) (startVertex k j 2) =
      startScale k j*(startScale k j*(-(3/2:ℝ)*(1+(height (j.val+1))^2)-6*(oscillation (j.val+1))^2)+3/2) := by
  have h := wolfe_relative_inner k (some (j,0)) (some (j,2))
  rw [startScale_p,startScale_s,vertices_p,vertices_s,real_inner_comm (s j) (p j),s_inner_p_same] at h
  have hr := start_r_s_price k j
  rw [inner_sub_left] at h hr ⊢
  change inner ℝ (startVertex k j 0) (startVertex k j 2)-
    inner ℝ (wolfeVertices k none) (startVertex k j 2)=_ at h
  rw [← sub_sub_sub_cancel_right (inner ℝ (startVertex k j 1) (startVertex k j 2))
    (inner ℝ (startVertex k j 0) (startVertex k j 2)) (inner ℝ (wolfeVertices k none) (startVertex k j 2)),hr,h]
  simp only [startScale]
  ring

end
end SPLP.Simplex
