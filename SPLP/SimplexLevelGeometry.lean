/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAnchorGeometry

namespace SPLP.Simplex
noncomputable section

/-- Reference level zero is the base vertex; level j+1 contains p,r,s. -/
def vertexLevel {k : ℕ} : Coord k → ℕ
  | none => 0
  | some (j,_) => j.val+1

theorem vertex_base_coordinate_nonneg (k : ℕ) (i : Coord k) : 0 ≤ vertices k i none := by
  rcases i with _ | ⟨j,t⟩
  · simp [vertices,base]
  · fin_cases t <;> simp [vertices,p,r,s,prefixOptimum]
    exact (a_pos j.val).le

theorem vertex_nonoscillating_coordinate_nonneg (k : ℕ) (i : Coord k) (j : Fin k) (t : Fin 3)
    (ht : t ≠ 1) : 0 ≤ vertices k i (some (j,t)) := by
  rcases i with _ | ⟨l,u⟩
  · simp [vertices,base]
  · fin_cases t <;> try contradiction
    all_goals fin_cases u
    all_goals by_cases hl : l=j
    all_goals simp [vertices,p,r,s,prefixOptimum,hl,eq_comm]
    all_goals have ha := a_pos l.val
    all_goals have hh := height_pos (l.val+1)
    all_goals have hjh := height_pos (j.val+1)
    all_goals positivity

theorem vertex_oscillating_coordinate_zero (k : ℕ) (i : Coord k) (j : Fin k)
    (hi : vertexLevel i ≠ j.val+1) : vertices k i (some (j,1)) = 0 := by
  rcases i with _ | ⟨l,u⟩
  · simp [vertices,base]
  · have hlj : l ≠ j := by intro h; subst l; exact hi rfl
    fin_cases u <;> simp [vertices,p,r,s,prefixOptimum,Ne.symm hlj]

/-- Different levels share only nonnegative coordinate contributions. -/
theorem different_levels_inner_nonneg (k : ℕ) (i j : Coord k)
    (hij : vertexLevel i ≠ vertexLevel j) : 0 ≤ inner ℝ (vertices k i) (vertices k j) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  apply Finset.sum_nonneg
  intro x _
  rcases x with _ | ⟨l,t⟩
  · exact mul_nonneg (vertex_base_coordinate_nonneg k j) (vertex_base_coordinate_nonneg k i)
  · by_cases ht : t=1
    · subst t
      by_cases hi : vertexLevel i=l.val+1
      · have hj : vertexLevel j ≠ l.val+1 := by intro hj; exact hij (hi.trans hj.symm)
        rw [vertex_oscillating_coordinate_zero k j l hj,zero_mul]
      · rw [vertex_oscillating_coordinate_zero k i l hi,mul_zero]
    · exact mul_nonneg (vertex_nonoscillating_coordinate_nonneg k j l t ht)
        (vertex_nonoscillating_coordinate_nonneg k i l t ht)

end
end SPLP.Simplex
