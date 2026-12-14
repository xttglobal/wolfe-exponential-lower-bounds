/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexFirstPair

namespace SPLP.Simplex
noncomputable section

def pairMidpoint (k : ℕ) (j : Fin k) := (1/2:ℝ) • (startVertex k j 1+startVertex k j 2)

theorem start_pair_norms (k : ℕ) (j : Fin k) : ‖startVertex k j 1‖^2=‖startVertex k j 2‖^2 := by
  have hrr := terminal_inner_same j false false
  have hss := terminal_inner_same j true true
  have hr : ‖r j‖^2=‖s j‖^2 := by
    simpa only [terminalVertex,terminalMap,Bool.false_eq_true,if_false,if_true,vertices_r,vertices_s,real_inner_self_eq_norm_sq] using hrr.trans hss.symm
  simp only [startVertex,wolfeVertices,Anchor.vertices,nnlsColumns,Diagonal.columns,
    Function.comp_apply,vertices_r,vertices_s,nnlsWeight_r,nnlsWeight_s,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Lift.column,Lift.target,Lift.attach_norm_sq,real_inner_smul_left,Lift.attach_inner,
    inner_zero_right,one_mul,zero_add,hr]

theorem first_r_pair_point (k : ℕ) (j : Fin k) : firstPairPoint k j 1=pairMidpoint k j := by
  change NegativePair.point (startVertex k j 1) (startVertex k j 2)=_
  exact NegativePair.point_eq_midpoint (first_pair_negative k j 1) (start_pair_norms k j)

theorem first_s_pair_point (k : ℕ) (j : Fin k) : firstPairPoint k j 2=pairMidpoint k j := by
  change NegativePair.point (startVertex k j 2) (startVertex k j 1)=_
  have hneg : inner ℝ (startVertex k j 2) (startVertex k j 1) < 0 := first_pair_negative k j 2
  rw [NegativePair.point_eq_midpoint hneg (start_pair_norms k j).symm]
  simp only [pairMidpoint,add_comm]

theorem reference_pair_sum_inner (k : ℕ) (j : Fin k) (i : Coord k) :
    0 ≤ inner ℝ (vertices k i) (r j)+inner ℝ (vertices k i) (s j) := by
  have he : inner ℝ (vertices k i) (r j)+inner ℝ (vertices k i) (s j) =
      2*height (j.val+1)*vertices k i (some (j,0)) := by
    simp only [r,s,inner_add_right,inner_sub_right,EuclideanSpace.inner_single_right,conj_trivial]
    ring
  rw [he]
  exact mul_nonneg (by have h := height_pos (j.val+1); positivity)
    (vertex_nonoscillating_coordinate_nonneg k i j 0 (by decide))

/-- At the completed r/s segment, the anchor beats every nonanchor
vertex, including later levels and the same-level p vertex. -/
theorem pair_midpoint_anchor_strict (k : ℕ) (j : Fin k) (i : Coord k) :
    inner ℝ (wolfeVertices k none) (pairMidpoint k j)<
      inner ℝ (wolfeVertices k (some i)) (pairMidpoint k j) := by
  have hr := wolfe_relative_inner k i (some (j,1))
  have hs := wolfe_relative_inner k i (some (j,2))
  rw [vertices_r] at hr
  rw [vertices_s,startScale_s] at hs
  change inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) (startVertex k j 1)=
    (anchorRadius k*nnlsWeight k i)*(startScale k j*(inner ℝ (vertices k i) (r j)+1)-1) at hr
  change inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) (startVertex k j 2)=_ at hs
  have he : inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) (pairMidpoint k j) =
      (anchorRadius k*nnlsWeight k i)*
        (startScale k j*((inner ℝ (vertices k i) (r j)+inner ℝ (vertices k i) (s j))/2+1)-1) := by
    simp only [pairMidpoint,inner_smul_right,inner_add_right,hr,hs]
    ring
  have hprod := mul_nonneg (by linarith [startScale_gt_two k j] : 0≤startScale k j)
    (div_nonneg (reference_pair_sum_inner k j i) (by norm_num : (0:ℝ)≤2))
  have hp : 0<(anchorRadius k*nnlsWeight k i)*
      (startScale k j*((inner ℝ (vertices k i) (r j)+inner ℝ (vertices k i) (s j))/2+1)-1) :=
    mul_pos (by linarith [anchorRadius_weight_gt_two k i]) (by nlinarith [startScale_gt_two k j])
  rw [← he,inner_sub_left] at hp
  exact sub_pos.mp hp

theorem pair_midpoint_mem_level (k : ℕ) (j : Fin k) :
    pairMidpoint k j ∈ convexHull ℝ (levelInput k (j.val+1)) := by
  have hx := subset_convexHull ℝ _ (levelInput_mem k (some (j,1)))
  have hy := subset_convexHull ℝ _ (levelInput_mem k (some (j,2)))
  have hh := (convex_convexHull ℝ (levelInput k (j.val+1))) hx hy
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simpa only [pairMidpoint,startVertex,smul_add] using hh

theorem pair_midpoint_enters_anchor (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (pairMidpoint k j)=wolfeVertices k none ∧
      inner ℝ (o (pairMidpoint k j)) (pairMidpoint k j)<‖pairMidpoint k j‖^2 := by
  have hchoice : o (pairMidpoint k j)=wolfeVertices k none := by
    obtain ⟨i,hi⟩ := (ho (pairMidpoint k j)).1
    cases i with
    | none => exact hi.symm
    | some i =>
      have hs := pair_midpoint_anchor_strict k j i
      have hm := (ho (pairMidpoint k j)).2 none
      rw [hi] at hs
      exact (not_lt_of_ge hm hs).elim
  exact ⟨hchoice,lt_of_le_of_lt ((ho _).2 none)
    (preanchor_anchor_improves k (j.val+1) (pair_midpoint_mem_level k j))⟩

end
end SPLP.Simplex
