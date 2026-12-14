/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexImplementationEncoding

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- All clauses of the printed all-start theorem: actual runs for every
start, the three-row exact count table, strict entering, arbitrary legal
deletion policies, an attained minimum, the common explicit optimum and its
certificate, and polynomial intermediate lengths for the stated implementation. -/
theorem wolfe_allstarts_complete (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    (∀ i, Nonempty (WolfeRun o (wolfeVertices k i) (vertexStartCount k i))) ∧
    (∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N),
      N=vertexStartCount k i ∧ run.point N=wolfeOptimum k ∧
      ‖run.point N‖^2=a k/(1+a k) ∧ RunBinaryEncoded run (500000000*(k+1)^9)) ∧
    (∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
      (m : ℕ), m < N → ∃ j : Option (Coord k), o (run.point m)=wolfeVertices k j ∧
      inner ℝ (o (run.point m)) (run.point m) < ‖run.point m‖^2 ∧
      ∀ l : Option (Coord k), l≠j →
        inner ℝ (o (run.point m)) (run.point m) < inner ℝ (wolfeVertices k l) (run.point m)) ∧
    (∀ (i : Option (Coord k))
      (o' : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
      IsVertexLinopt (wolfeVertices k) o' →
      ∀ (N N' : ℕ) (run : WolfeRun o (wolfeVertices k i) N) (run' : WolfeRun o' (wolfeVertices k i) N'),
        N=N' ∧ ∀ m ≤ N, run.corral m=run'.corral m ∧ run.point m=run'.point m) ∧
    ((∀ (i : Option (Coord k)) (N : ℕ) (_run : WolfeRun o (wolfeVertices k i) N), 2^(k+1)-1 ≤ N) ∧
      ∃ i : Option (Coord k), Nonempty (WolfeRun o (wolfeVertices k i) (2^(k+1)-1))) ∧
    (wolfeOptimum k ∈ convexHull ℝ (Set.range (wolfeVertices k)) ∧
      (∀ j, ‖wolfeOptimum k‖^2 ≤ inner ℝ (wolfeVertices k j) (wolfeOptimum k)) ∧
      ∀ v ∈ convexHull ℝ (Set.range (wolfeVertices k)), ‖wolfeOptimum k‖ ≤ ‖v‖) ∧
    ImplementationEncoded k := by
  refine ⟨fun i => wolfe_all_start_count_exists k i ho,
    fun i N run => wolfe_all_start_count_and_terminal k i ho run,
    fun i N run m hm => wolfe_all_start_unique_entering k i ho run m hm,
    ?_,wolfe_all_start_minimum k ho,?_,wolfe_implementation_encoded k⟩
  · intro i o' ho' N N' run run'
    exact wolfe_all_start_policy_independent k i ho ho' run run'
  · exact ⟨wolfeOptimum_mem_convexHull k,wolfeOptimum_vertex_certificate k,
      (wolfe_optimum_certificate k).2.2.2.2.2.1⟩

end
end SPLP.Simplex
