/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PairedCorral
import SPLP.WolfeRun

namespace SPLP.NegativePair
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def theta (x y : E) : ℝ := (‖y‖^2-inner ℝ x y)/‖x-y‖^2

def point (x y : E) : E := theta x y • x+(1-theta x y) • y

def family (x y : E) : Fin 2 → E := ![x,y]
def weights (x y : E) : Fin 2 → ℝ := ![theta x y,1-theta x y]

theorem ne {x y : E} (h : inner ℝ x y<0) : x≠y := by
  intro he
  subst y
  rw [real_inner_self_eq_norm_sq] at h
  exact (not_lt_of_ge (sq_nonneg ‖x‖)) h

theorem denominator_pos {x y : E} (h : inner ℝ x y<0) : 0<‖x-y‖^2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne h)))

theorem theta_bounds {x y : E} (h : inner ℝ x y<0) : 0<theta x y ∧ theta x y<1 := by
  have hd := denominator_pos h
  have he := norm_sub_sq_real x y
  constructor
  · exact div_pos (by nlinarith [sq_nonneg ‖y‖]) hd
  · apply (div_lt_one hd).mpr
    nlinarith [sq_nonneg ‖x‖]

theorem stationary {x y : E} (h : inner ℝ x y<0) :
    inner ℝ x (point x y)=inner ℝ y (point x y) := by
  have ht : theta x y*‖x-y‖^2=‖y‖^2-inner ℝ x y :=
    div_mul_cancel₀ _ (denominator_pos h).ne'
  rw [norm_sub_sq_real] at ht
  simp only [point,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm x y]
  nlinarith only [ht]

theorem weights_sum (x y : E) : ∑ i,weights x y i=1 := by simp [weights,Fin.sum_univ_two]

theorem weights_positive {x y : E} (h : inner ℝ x y<0) : ∀ i,0<weights x y i := by
  intro i
  fin_cases i
  · exact (theta_bounds h).1
  · exact sub_pos.mpr (theta_bounds h).2

theorem weighted_point (x y : E) : ∑ i,weights x y i • family x y i=point x y := by
  simp [weights,family,point,Fin.sum_univ_two]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem family_range (x y : E) : Set.range (family x y)={x,y} := by
  ext z
  simp [family,or_comm]

theorem corral {x y : E} (h : inner ℝ x y<0) : IsCorralAt ({x,y} : Set E) (point x y) := by
  have hp : AffineIndependent ℝ (family x y) := by
    exact affineIndependent_of_ne ℝ (ne h)
  have hc := corral_of_positive_stationarity (family x y) hp (weights x y)
    (weights_positive h) (weights_sum x y) (inner ℝ x (point x y)) (by
      intro i
      rw [weighted_point]
      fin_cases i
      · rfl
      · exact (stationary h).symm)
  rwa [family_range,weighted_point] at hc

theorem point_eq_midpoint {x y : E} (h : inner ℝ x y<0) (hn : ‖x‖^2=‖y‖^2) :
    point x y=(1/2:ℝ) • (x+y) := by
  have ht : theta x y=1/2 := by
    apply (div_eq_iff (denominator_pos h).ne').mpr
    rw [norm_sub_sq_real,hn]
    ring
  simp only [point,ht,smul_add]
  congr 1
  norm_num

end
end SPLP.NegativePair
