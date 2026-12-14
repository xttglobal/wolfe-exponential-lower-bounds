/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPreanchorGeometry
import SPLP.WolfeInputHull

namespace SPLP.Simplex
noncomputable section

theorem levelInput_mem (k : ℕ) (i : Coord k) :
    wolfeVertices k (some i) ∈ levelInput k (vertexLevel i) := ⟨i,rfl,rfl⟩

/-- Until the first anchor insertion, every completed state of any actual
prefix stays within the convex hull of its starting reference level. -/
theorem wolfe_preanchor_states (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Coord k) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some i)) N)
    (m : ℕ) (hm : m ≤ N) (hno : ∀ t<m, o (run.point t) ≠ wolfeVertices k none) :
    run.corral m ⊆ levelInput k (vertexLevel i) ∧
      run.point m ∈ convexHull ℝ (levelInput k (vertexLevel i)) := by
  induction m with
  | zero =>
    rw [run.initial,run.initial_corral]
    exact ⟨Set.singleton_subset_iff.mpr (levelInput_mem k i),subset_convexHull ℝ _ (levelInput_mem k i)⟩
  | succ m ih =>
    have hprev := ih (by omega) (fun t ht => hno t (by omega))
    have hchoice := (preanchor_linopt_isolation k (vertexLevel i) ho hprev.2).2
    have hor : o (run.point m) ∈ levelInput k (vertexLevel i) := by
      rcases hchoice with h | ⟨j,hj,h⟩
      · exact (hno m (by omega) h).elim
      · rw [h]; exact ⟨j,hj,rfl⟩
    exact (run.step m (by omega)).output_in_hull hprev.1 hor

/-- Full no-interference conclusion for arbitrary actual prefixes, with
no completed-run, corral-size or prescribed-trajectory premise. -/
theorem wolfe_start_isolation (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Coord k) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some i)) N)
    (hno : ∀ t<N, o (run.point t) ≠ wolfeVertices k none) :
    inner ℝ (o (run.point N)) (run.point N) < ‖run.point N‖^2 ∧
      (o (run.point N)=wolfeVertices k none ∨
        ∃ j : Coord k, vertexLevel j=vertexLevel i ∧ o (run.point N)=wolfeVertices k (some j)) :=
  preanchor_linopt_isolation k (vertexLevel i) ho (wolfe_preanchor_states k ho i run N le_rfl hno).2

/-- At the base reference vertex the anchor strictly beats every other
input vertex, including the starting vertex itself. -/
theorem wolfe_base_start_strict (k : ℕ) :
    ∀ j : Option (Coord k), j ≠ none →
      inner ℝ (wolfeVertices k none) (wolfeVertices k (some none)) <
        inner ℝ (wolfeVertices k j) (wolfeVertices k (some none)) := by
  intro j hj
  cases j with
  | none => exact (hj rfl).elim
  | some j =>
    have hy : wolfeVertices k (some none) ∈ convexHull ℝ (levelInput k 0) :=
      subset_convexHull ℝ _ (levelInput_mem k none)
    cases j with
    | none =>
      simpa only [real_inner_self_eq_norm_sq] using preanchor_anchor_improves k 0 hy
    | some j =>
      exact preanchor_outside_price k 0 hy (some j) (by simp [vertexLevel])

theorem wolfe_base_start_enters_anchor (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    o (wolfeVertices k (some none)) = wolfeVertices k none := by
  obtain ⟨j,hj⟩ := (ho (wolfeVertices k (some none))).1
  by_cases h : j=none
  · subst j; exact hj.symm
  · have hh := wolfe_base_start_strict k j h
    have hmin := (ho (wolfeVertices k (some none))).2 none
    rw [hj] at hh
    linarith

/-- The level predicate is exactly the printed three-vertex set. -/
theorem levelInput_eq_three (k : ℕ) (j : Fin k) :
    levelInput k (j.val+1) = {wolfeVertices k (some (some (j,0))),
      wolfeVertices k (some (some (j,1))),wolfeVertices k (some (some (j,2)))} := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases i with _ | ⟨l,t⟩
    · simp [vertexLevel] at hi
    · have he : l=j := Fin.ext (by change l.val+1=j.val+1 at hi; omega)
      subst l
      fin_cases t <;> simp
  · intro hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact levelInput_mem k (some (j,0))
    · exact levelInput_mem k (some (j,1))
    · exact levelInput_mem k (some (j,2))

/-- The level-isolation assertion in its literal four-vertex form. -/
theorem wolfe_start_isolation_level (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k (some (some (j,t)))) N)
    (hno : ∀ m<N, o (run.point m) ≠ wolfeVertices k none) :
    o (run.point N) ∈ ({wolfeVertices k none,wolfeVertices k (some (some (j,0))),
      wolfeVertices k (some (some (j,1))),wolfeVertices k (some (some (j,2)))} : Set _) := by
  rcases (wolfe_start_isolation k ho (some (j,t)) run hno).2 with h | ⟨i,hi,h⟩
  · rw [h]; exact Set.mem_insert _ _
  · have hm : o (run.point N) ∈ levelInput k (j.val+1) := by rw [h]; exact ⟨i,hi,rfl⟩
    rw [levelInput_eq_three] at hm
    exact Set.mem_insert_of_mem _ hm

end
end SPLP.Simplex
