/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLevelGeometry
import SPLP.AnchorMajor

namespace SPLP.Simplex
noncomputable section

def levelInput (k l : ℕ) : Set (EuclideanSpace ℝ (Option (Coord k))) :=
  (fun i => wolfeVertices k (some i)) '' {i | vertexLevel i=l}

theorem wolfe_anchor_inner_nonanchor (k : ℕ) (i : Coord k) :
    inner ℝ (wolfeVertices k none) (wolfeVertices k (some i)) = 1-anchorRadius k*nnlsWeight k i := by
  simp only [wolfeVertices,Anchor.vertices,nnlsColumns,Diagonal.columns,Function.comp_apply,
    inner_neg_left,inner_sub_right,inner_smul_right,Lift.column,Lift.target,Lift.attach_inner,
    inner_zero_left,one_mul,zero_add]
  ring

theorem wolfe_relative_inner (k : ℕ) (i j : Coord k) :
    inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) (wolfeVertices k (some j)) =
      (anchorRadius k*nnlsWeight k i)*
        ((anchorRadius k*nnlsWeight k j)*(inner ℝ (vertices k i) (vertices k j)+1)-1) := by
  change inner ℝ ((anchorRadius k • nnlsColumns k i-Lift.target)-(-Lift.target))
    (anchorRadius k • nnlsColumns k j-Lift.target) = _
  rw [sub_neg_eq_add,sub_add_cancel]
  simp only [nnlsColumns,Diagonal.columns,Function.comp_apply,real_inner_smul_left,
    inner_sub_right,inner_smul_right,Lift.column,Lift.target,Lift.attach_inner,
    inner_zero_right,one_mul,zero_add]
  ring

theorem wolfe_outside_relative_lower (k : ℕ) (i j : Coord k)
    (hij : vertexLevel i ≠ vertexLevel j) :
    anchorRadius k*nnlsWeight k i ≤
      inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) (wolfeVertices k (some j)) := by
  rw [wolfe_relative_inner]
  have hj := anchorRadius_weight_gt_two k j
  have hi := anchorRadius_weight_gt_two k i
  have hcross := different_levels_inner_nonneg k i j hij
  have hp := mul_nonneg (by linarith : 0 ≤ anchorRadius k*nnlsWeight k j) hcross
  nlinarith

/-- Linear lower bounds extend to every convex combination, including
points obtained by any legal correction and not just selected formulas. -/
theorem inner_lower_on_hull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {v : E} {a : ℝ} (hS : ∀ x ∈ S, a ≤ inner ℝ v x)
    {y : E} (hy : y ∈ convexHull ℝ S) : a ≤ inner ℝ v y := by
  apply convexHull_min hS _ hy
  intro x hx z hz b c hb hc hbc
  change a ≤ inner ℝ v x at hx
  change a ≤ inner ℝ v z at hz
  change a ≤ inner ℝ v (b • x+c • z)
  simp only [inner_add_right,inner_smul_right]
  have he : b*a+c*a=a := by rw [← add_mul,hbc,one_mul]
  linarith [mul_le_mul_of_nonneg_left hx hb,mul_le_mul_of_nonneg_left hz hc]

theorem preanchor_anchor_improves (k l : ℕ) {y : EuclideanSpace ℝ (Option (Coord k))}
    (hy : y ∈ convexHull ℝ (levelInput k l)) :
    inner ℝ (wolfeVertices k none) y < ‖y‖^2 := by
  have h : 1 ≤ inner ℝ (-wolfeVertices k none) y := by
    apply inner_lower_on_hull _ hy
    rintro x ⟨i,_,rfl⟩
    rw [inner_neg_left,wolfe_anchor_inner_nonanchor]
    linarith [anchorRadius_weight_gt_two k i]
  rw [inner_neg_left] at h
  nlinarith [sq_nonneg ‖y‖]

theorem preanchor_outside_price (k l : ℕ) {y : EuclideanSpace ℝ (Option (Coord k))}
    (hy : y ∈ convexHull ℝ (levelInput k l)) (i : Coord k) (hi : vertexLevel i ≠ l) :
    inner ℝ (wolfeVertices k none) y < inner ℝ (wolfeVertices k (some i)) y := by
  have h : anchorRadius k*nnlsWeight k i ≤ inner ℝ (wolfeVertices k (some i)-wolfeVertices k none) y := by
    apply inner_lower_on_hull _ hy
    rintro x ⟨j,hj,rfl⟩
    exact wolfe_outside_relative_lower k i j (by intro he; exact hi (he.trans hj))
  rw [inner_sub_left] at h
  linarith [anchorRadius_weight_gt_two k i]

/-- The anchor is improving and every linopt choice lies in its level or
is the anchor, for every preanchor convex combination of a single level. -/
theorem preanchor_linopt_isolation (k l : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {y : EuclideanSpace ℝ (Option (Coord k))}
    (hy : y ∈ convexHull ℝ (levelInput k l)) :
    inner ℝ (o y) y < ‖y‖^2 ∧
      (o y=wolfeVertices k none ∨ ∃ i : Coord k, vertexLevel i=l ∧ o y=wolfeVertices k (some i)) := by
  refine ⟨lt_of_le_of_lt ((ho y).2 none) (preanchor_anchor_improves k l hy),?_⟩
  obtain ⟨j,hj⟩ := (ho y).1
  cases j with
  | none => exact Or.inl hj.symm
  | some j =>
    right
    refine ⟨j,?_,hj.symm⟩
    by_contra h
    have hh := preanchor_outside_price k l hy j h
    have hm := (ho y).2 none
    rw [hj] at hh
    linarith

end
end SPLP.Simplex
