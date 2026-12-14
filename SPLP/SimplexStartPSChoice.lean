/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexStartPSSigns
import SPLP.NegativePairPrices

namespace SPLP.Simplex
noncomputable section

def startPSChoice (k : ℕ) (j : Fin k) : Option (Coord k) :=
  if j.val=0 then some (some (j,1)) else none

theorem start_ps_mem_level (k : ℕ) (j : Fin k) :
    firstPairPoint k j 0 ∈ convexHull ℝ (levelInput k (j.val+1)) :=
  NegativePair.point_mem_convexHull (first_pair_negative k j 0)
    (levelInput_mem k (some (j,0))) (levelInput_mem k (some (j,2)))

theorem start_ps_endpoint_prices (k : ℕ) (j : Fin k) :
    inner ℝ (startVertex k j 0) (firstPairPoint k j 0)=‖firstPairPoint k j 0‖^2 ∧
    inner ℝ (startVertex k j 2) (firstPairPoint k j 0)=‖firstPairPoint k j 0‖^2 :=
  ⟨NegativePair.left_price (first_pair_negative k j 0),NegativePair.right_price (first_pair_negative k j 0)⟩

theorem start_ps_global_unique (k : ℕ) (j : Fin k) :
    ∀ i : Option (Coord k), i≠startPSChoice k j →
      inner ℝ (wolfeVertices k (startPSChoice k j)) (firstPairPoint k j 0)<
        inner ℝ (wolfeVertices k i) (firstPairPoint k j 0) := by
  have hA := preanchor_anchor_improves k (j.val+1) (start_ps_mem_level k j)
  obtain ⟨hp,hs⟩ := start_ps_endpoint_prices k j
  have hlocal (u : Fin 3) (hu : some (some (j,u))≠startPSChoice k j) :
      inner ℝ (wolfeVertices k (startPSChoice k j)) (firstPairPoint k j 0)<
        inner ℝ (startVertex k j u) (firstPairPoint k j 0) := by
    by_cases hj : j.val=0
    · have hr := start_ps_r_price_negative k j hj
      rw [inner_sub_left] at hr
      simp only [startPSChoice,if_pos hj] at hu ⊢
      change inner ℝ (startVertex k j 1) _ < _
      have hcase : u=0 ∨ u=1 ∨ u=2 := by omega
      rcases hcase with rfl | rfl | rfl
      · rw [hp]; exact (sub_neg.mp hr).trans hA
      · exact (hu rfl).elim
      · rw [hs]; exact (sub_neg.mp hr).trans hA
    · have hr := start_ps_r_price_positive k j (by omega)
      rw [inner_sub_left] at hr
      simp only [startPSChoice,if_neg hj]
      have hcase : u=0 ∨ u=1 ∨ u=2 := by omega
      rcases hcase with rfl | rfl | rfl
      · rw [hp]; exact hA
      · exact sub_pos.mp hr
      · rw [hs]; exact hA
  have hle : inner ℝ (wolfeVertices k (startPSChoice k j)) (firstPairPoint k j 0) ≤
      inner ℝ (wolfeVertices k none) (firstPairPoint k j 0) := by
    by_cases hj : j.val=0
    · simp only [startPSChoice,if_pos hj]
      exact (sub_neg.mp (by simpa only [inner_sub_left,startVertex] using start_ps_r_price_negative k j hj)).le
    · simp only [startPSChoice,if_neg hj,le_refl]
  intro i hi
  cases i with
  | none =>
    by_cases hj : j.val=0
    · simp only [startPSChoice,if_pos hj]
      exact sub_neg.mp (by simpa only [inner_sub_left,startVertex] using start_ps_r_price_negative k j hj)
    · exact (hi (by simp [startPSChoice,hj])).elim
  | some i =>
    by_cases hl : vertexLevel i=j.val+1
    · rcases i with _ | ⟨l,u⟩
      · simp [vertexLevel] at hl
      · have he : l=j := Fin.ext (by change l.val+1=j.val+1 at hl; omega)
        subst l
        exact hlocal u hi
    · exact hle.trans_lt (preanchor_outside_price k (j.val+1) (start_ps_mem_level k j) i hl)

/-- The actual second choice is r at level one and the anchor at every
higher starting level, with strict global uniqueness and improvement. -/
theorem wolfe_p_start_second_entering (k : ℕ) (j : Fin k)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (firstPairPoint k j 0)=wolfeVertices k (startPSChoice k j) ∧
      inner ℝ (o (firstPairPoint k j 0)) (firstPairPoint k j 0)<‖firstPairPoint k j 0‖^2 := by
  have hchoice : o (firstPairPoint k j 0)=wolfeVertices k (startPSChoice k j) := by
    obtain ⟨i,hi⟩ := (ho (firstPairPoint k j 0)).1
    by_cases he : i=startPSChoice k j
    · subst i; exact hi.symm
    · have hs := start_ps_global_unique k j i he
      have hm := (ho (firstPairPoint k j 0)).2 (startPSChoice k j)
      rw [hi] at hs
      exact (not_lt_of_ge hm hs).elim
  exact ⟨hchoice,lt_of_le_of_lt ((ho _).2 none)
    (preanchor_anchor_improves k (j.val+1) (start_ps_mem_level k j))⟩

end
end SPLP.Simplex
