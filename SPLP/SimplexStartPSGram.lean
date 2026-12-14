/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexRSRetention

namespace SPLP.Simplex
noncomputable section

theorem prefixOptimum_inner_self {k l : ℕ} (hl : l≤k) :
    inner ℝ (prefixOptimum k l) (prefixOptimum k l)=a l := by
  have hcoord : inner ℝ (prefixOptimum k l) (prefixOptimum k l)=
      a l*a l+(∑ j∈Finset.univ.filter (fun j : Fin k => j.val<l),
        (64:ℝ)^(j.val+1))*a l*a l := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_option,
      Fintype.sum_prod_type,Fin.sum_univ_three,prefixOptimum_none,prefixOptimum_some]
    simp only [true_and,Fin.reduceEq,false_and,if_false,mul_zero,add_zero]
    rw [Finset.sum_filter,Finset.sum_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [← square_power_eight]; ring
    · ring
  rw [hcoord,sum_fin_prefix hl (fun j => (64:ℝ)^(j+1))]
  have hm : 1+∑ j∈Finset.range l,(64:ℝ)^(j+1)=mass l := by
    rw [mass,Finset.sum_range_succ']
    simp [add_comm]
  calc
    _=(a l*(1+∑ j∈Finset.range l,(64:ℝ)^(j+1)))*a l := by ring
    _=a l := by rw [hm,a_mul_mass,one_mul]

theorem p_inner_self_same {k : ℕ} (j : Fin k) :
    inner ℝ (p j) (p j)=a j.val/4+2*(height (j.val+1))^2+(oscillation (j.val+1))^2 := by
  simp only [p,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,conj_trivial,
    prefixOptimum_inner_self j.isLt.le]
  simp
  ring

theorem wolfe_nonanchor_inner (k : ℕ) (i j : Coord k) :
    inner ℝ (wolfeVertices k (some i)) (wolfeVertices k (some j))=
      (anchorRadius k*nnlsWeight k i)*(anchorRadius k*nnlsWeight k j)*
      (1+inner ℝ (vertices k i) (vertices k j))-
      anchorRadius k*nnlsWeight k i-anchorRadius k*nnlsWeight k j+1 := by
  have h := wolfe_relative_inner k i j
  rw [inner_sub_left,wolfe_anchor_inner_nonanchor] at h
  linarith

theorem start_p_norm_sq (k : ℕ) (j : Fin k) :
    ‖startVertex k j 0‖^2=(25/4:ℝ)*(startScale k j)^2*
      (1+a j.val/4+2*(height (j.val+1))^2+(oscillation (j.val+1))^2)-5*startScale k j+1 := by
  rw [← real_inner_self_eq_norm_sq,startVertex,wolfe_nonanchor_inner,startScale_p,vertices_p,p_inner_self_same]
  ring

theorem start_s_norm_sq (k : ℕ) (j : Fin k) :
    ‖startVertex k j 2‖^2=(startScale k j)^2*
      (1+(height (j.val+1))^2+16*(oscillation (j.val+1))^2)-2*startScale k j+1 := by
  have hs : inner ℝ (s j) (s j)=(height (j.val+1))^2+16*(oscillation (j.val+1))^2 :=
    terminal_inner_same j true true
  rw [← real_inner_self_eq_norm_sq,startVertex,wolfe_nonanchor_inner,startScale_s,vertices_s,hs]
  ring

theorem start_p_s_inner (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 0) (startVertex k j 2)=
      (5/2:ℝ)*(startScale k j)^2*(1+(height (j.val+1))^2-4*(oscillation (j.val+1))^2)-
      (7/2:ℝ)*startScale k j+1 := by
  rw [startVertex,startVertex,wolfe_nonanchor_inner,startScale_p,startScale_s,
    vertices_p,vertices_s,real_inner_comm (s j) (p j),s_inner_p_same]
  ring

end
end SPLP.Simplex
