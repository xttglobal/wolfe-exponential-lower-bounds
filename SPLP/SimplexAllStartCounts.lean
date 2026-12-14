/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAllStartChoices
import SPLP.WolfeTerminalOptimality
import SPLP.SimplexPriceEncoding

namespace SPLP.Simplex
noncomputable section

/-- The literal three rows of the all-start count table. A Lean level j
has printed index j.val+1. Initializing the singleton costs no cycle. -/
def vertexStartCount (k : ℕ) : Option (Coord k) → ℕ
  | none => 4*2^k-3
  | some none => 4*2^k-3
  | some (some (j,t)) => if t=0 then 4*2^k-2^(j.val+2) else 4*2^k-2^(j.val+2)-1

theorem vertexStartCount_level (k : ℕ) (j : Fin k) (t : Fin 3) :
    vertexStartCount k (some (some (j,t)))=levelStartCount k j t := by
  by_cases ht : t=0
  · subst t;simp only [vertexStartCount,ite_true,levelStartCount_p]
  · simp only [vertexStartCount,if_neg ht,levelStartCount_rs k j t ht]

theorem wolfe_all_start_count_exists (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    Nonempty (WolfeRun o (wolfeVertices k i) (vertexStartCount k i)) := by
  rcases i with _ | (_ | ⟨j,t⟩)
  · exact wolfe_count_exists k ho
  · exact wolfe_base_count_exists k ho
  · rw [vertexStartCount_level]
    exact wolfe_level_count_exists k j t ho

/-- No stopping or extension premise is imposed on the executed prefix.
The bounds quantify over both permitted minor-deletion conventions. -/
theorem wolfe_all_start_execution_exact (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k i) N) :
    N≤vertexStartCount k i ∧
      ((‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N)) ↔ N=vertexStartCount k i) ∧
      (N<vertexStartCount k i → ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n) := by
  rcases i with _ | (_ | ⟨j,t⟩)
  · exact wolfe_execution_exact k ho run
  · exact wolfe_base_execution_exact k ho run
  · rw [vertexStartCount_level]
    exact wolfe_level_execution_exact k j t ho run

theorem wolfe_all_start_major_count (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) : N=vertexStartCount k i :=
  (wolfe_all_start_execution_exact k i ho run.toPrefix).2.1.mp run.terminal

theorem wolfe_all_start_prefix_unique_entering (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (wolfeVertices k i) N) (hN : N<vertexStartCount k i) :
    ∃ j : Option (Coord k),o (run.point N)=wolfeVertices k j ∧
      inner ℝ (o (run.point N)) (run.point N)<‖run.point N‖^2 ∧
      ∀ l : Option (Coord k),l≠j →
        inner ℝ (o (run.point N)) (run.point N)< inner ℝ (wolfeVertices k l) (run.point N) := by
  rcases i with _ | (_ | ⟨j,t⟩)
  · obtain ⟨j,hj⟩ := wolfe_prefix_unique_entering k ho run hN
    exact ⟨some j,hj⟩
  · exact wolfe_base_prefix_unique_entering k ho run hN
  · rw [vertexStartCount_level] at hN
    exact wolfe_level_prefix_unique_entering k j t ho run hN

/-- Lower bound across every vertex, including the zero-level family. -/
theorem vertexStartCount_lower (k : ℕ) (i : Option (Coord k)) :
    2^(k+1)-1≤vertexStartCount k i := by
  have hp : 0<2^k := by positivity
  have he : 2^(k+1)=2*2^k := by rw [pow_succ];omega
  rcases i with _ | (_ | ⟨j,t⟩)
  · simp only [vertexStartCount,he];omega
  · simp only [vertexStartCount,he];omega
  · have hpow : 2^(j.val+2)≤2^(k+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [vertexStartCount,he] at *
    split_ifs <;> omega

/-- The minimum is attained at an r/s vertex of the last level (or at
either vertex when k=0), so it is an equality and not merely a lower bound. -/
theorem vertexStartCount_minimum (k : ℕ) :
    (∀ i : Option (Coord k),2^(k+1)-1≤vertexStartCount k i) ∧
      ∃ i : Option (Coord k),vertexStartCount k i=2^(k+1)-1 := by
  refine ⟨vertexStartCount_lower k,?_⟩
  cases k with
  | zero => exact ⟨none,by norm_num [vertexStartCount]⟩
  | succ k =>
    refine ⟨some (some (Fin.last k,1)),?_⟩
    have hp : 0<2^k := by positivity
    norm_num only [vertexStartCount,Fin.val_last,show (1:Fin 3)≠0 by decide,ite_false]
    simp only [pow_succ]
    omega

/-- All completed executions have the printed count and the same
explicit terminal point, with polynomial bounds for every run scalar.
Strict choices and prefix continuation are supplied by companion theorems. -/
theorem wolfe_all_start_count_and_terminal (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) :
    N=vertexStartCount k i ∧ run.point N=wolfeOptimum k ∧
      ‖run.point N‖^2=a k/(1+a k) ∧ RunBinaryEncoded run (500000000*(k+1)^9) :=
  ⟨wolfe_all_start_major_count k i ho run,wolfe_all_starts_terminal k ho i run⟩

/-- The minimum is over genuine completed algorithm executions, not
only over a numerical table whose runs might fail to exist. -/
theorem wolfe_all_start_minimum (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    (∀ (i : Option (Coord k)) (N : ℕ) (_run : WolfeRun o (wolfeVertices k i) N),2^(k+1)-1≤N) ∧
      ∃ i : Option (Coord k),Nonempty (WolfeRun o (wolfeVertices k i) (2^(k+1)-1)) := by
  refine ⟨?_,?_⟩
  · intro i N run
    rw [wolfe_all_start_major_count k i ho run]
    exact vertexStartCount_lower k i
  · obtain ⟨i,hi⟩ := (vertexStartCount_minimum k).2
    have h := wolfe_all_start_count_exists k i ho
    rw [hi] at h
    exact ⟨i,h⟩

theorem wolfe_all_start_unique_entering (k : ℕ) (i : Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m<N) :
    ∃ j : Option (Coord k),o (run.point m)=wolfeVertices k j ∧
      inner ℝ (o (run.point m)) (run.point m)<‖run.point m‖^2 ∧
      ∀ l : Option (Coord k),l≠j →
        inner ℝ (o (run.point m)) (run.point m)< inner ℝ (wolfeVertices k l) (run.point m) := by
  exact wolfe_all_start_prefix_unique_entering k i ho (run.toPrefix.truncate m hm.le)
    (by rwa [← wolfe_all_start_major_count k i ho run])

end
end SPLP.Simplex
