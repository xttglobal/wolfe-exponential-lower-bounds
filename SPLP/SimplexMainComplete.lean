/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexInputProgram
import SPLP.SimplexAllStartsComplete

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- The complete printed simplex main theorem, on the literal input.
The explicit input expressions have only the constants zero and one. Their
postorder trace supplies both the operation count and construction-register
bounds. Runtime statements quantify over arbitrary valid linopt oracles and
all legal deletion paths, with existence and prefix continuation included. -/
structure MainCertificate (k : ℕ) : Prop where
  dimension : Fintype.card (Option (Coord k)) = 3*k+2
  independent : AffineIndependent ℝ (wolfeVertices k)
  distinct : Function.Injective (wolfeVertices k)
  rational_input : ∀ i j, (Program.rationalInput k i j : ℝ)=wolfeVertices k i j
  divisions_valid : ∀ i j, (Program.input k i j).Valid
  construction_operations :
    (∑ i, ∑ j, (Program.input k i j).trace.length) ≤ 200000000*(k+1)^8
  construction_bits : ∀ i j q, q ∈ (Program.input k i j).trace →
    rationalBits q ≤ 80000000*(k+1)^6+3
  coordinate_bits : ∀ i j, rationalBits (Program.rationalInput k i j) ≤ 1600*(k+1)^4+3
  total_input_bits : (∑ i, ∑ j, rationalBits (Program.rationalInput k i j)) ≤ 15000*(k+1)^6
  initial_unique : ∀ i : Option (Coord k), i≠none →
    ‖wolfeVertices k none‖ < ‖wolfeVertices k i‖
  oracle_exists : ∃ o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k)),
    IsVertexLinopt (wolfeVertices k) o
  run_exists : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ i, Nonempty (WolfeRun o (wolfeVertices k i) (vertexStartCount k i))
  initial_count : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (N : ℕ) (_run : WolfeRun o (wolfeVertices k none) N), N=4*2^k-3
  prefix_execution : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfePrefix o (wolfeVertices k i) N),
      N≤vertexStartCount k i ∧
      ((‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N)) ↔ N=vertexStartCount k i) ∧
      (N<vertexStartCount k i → ∃ C y n,WolfeMajorCycle o (run.corral N) (run.point N) C y n)
  strict_entering : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfePrefix o (wolfeVertices k i) N),
      N<vertexStartCount k i →
      ∃ j : Option (Coord k), o (run.point N)=wolfeVertices k j ∧
      inner ℝ (o (run.point N)) (run.point N)<‖run.point N‖^2 ∧
      ∀ l : Option (Coord k), l≠j →
        inner ℝ (o (run.point N)) (run.point N)< inner ℝ (wolfeVertices k l) (run.point N)
  count_and_terminal :
    ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N),
      N=vertexStartCount k i ∧ run.point N=wolfeOptimum k ∧
      ‖run.point N‖^2=a k/(1+a k) ∧ RunBinaryEncoded run (500000000*(k+1)^9)
  policy_independent :
    ∀ (o o' : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o → IsVertexLinopt (wolfeVertices k) o' →
    ∀ (i : Option (Coord k)) (N N' : ℕ)
      (run : WolfeRun o (wolfeVertices k i) N) (run' : WolfeRun o' (wolfeVertices k i) N'),
      N=N' ∧ ∀ m ≤ N, run.corral m=run'.corral m ∧ run.point m=run'.point m
  attained_minimum :
    ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    (∀ (i : Option (Coord k)) (N : ℕ) (_run : WolfeRun o (wolfeVertices k i) N), 2^(k+1)-1≤N) ∧
      ∃ i : Option (Coord k), Nonempty (WolfeRun o (wolfeVertices k i) (2^(k+1)-1))
  implementation : ImplementationEncoded k
  optimum_formula : wolfeOptimum k=(1+a k)⁻¹ • Lift.attach (optimum k) (-a k) ∧
    ‖wolfeOptimum k‖^2=a k/(1+a k) ∧ 0<‖wolfeOptimum k‖^2
  optimum_certificate :
    (∀ i, 0≤wolfeOptimumWeights k i) ∧ (∑ i, wolfeOptimumWeights k i=1) ∧
    (∑ i, wolfeOptimumWeights k i • wolfeVertices k i=wolfeOptimum k) ∧
    wolfeOptimum k ∈ convexHull ℝ (Set.range (wolfeVertices k)) ∧
    (∀ i, ‖wolfeOptimum k‖^2≤ inner ℝ (wolfeVertices k i) (wolfeOptimum k)) ∧
    (∀ v ∈ convexHull ℝ (Set.range (wolfeVertices k)), ‖wolfeOptimum k‖≤‖v‖) ∧
    (∀ v ∈ convexHull ℝ (Set.range (wolfeVertices k)), ‖v‖≤‖wolfeOptimum k‖ → v=wolfeOptimum k)

/-- No construction, projection, termination or tie-policy premise is assumed. -/
theorem wolfe_main_complete (k : ℕ) : MainCertificate k where
  dimension := by rw [Fintype.card_option,coord_card]
  independent := wolfeVertices_affineIndependent k
  distinct := (wolfeVertices_affineIndependent k).injective
  rational_input := Program.rationalInput_eq k
  divisions_valid := Program.valid_input k
  construction_operations := Program.construction_operations k
  construction_bits := Program.construction_intermediate_bits k
  coordinate_bits := (Program.rationalInput_bits k).1
  total_input_bits := (Program.rationalInput_bits k).2
  initial_unique := wolfe_anchor_unique_initial k
  oracle_exists := ⟨PriceScan.oracle (wolfeVertices k) none,PriceScan.oracle_spec _ _⟩
  run_exists := fun _ ho i => wolfe_all_start_count_exists k i ho
  initial_count := fun _ ho _ run => wolfe_all_start_major_count k none ho run
  prefix_execution := fun _ ho i _ run => wolfe_all_start_execution_exact k i ho run
  strict_entering := fun _ ho i _ run hN => wolfe_all_start_prefix_unique_entering k i ho run hN
  count_and_terminal := fun _ ho i _ run => wolfe_all_start_count_and_terminal k i ho run
  policy_independent := fun _ _ ho ho' i _ _ run run' =>
    wolfe_all_start_policy_independent k i ho ho' run run'
  attained_minimum := fun _ ho => wolfe_all_start_minimum k ho
  implementation := wolfe_implementation_encoded k
  optimum_formula := wolfeOptimum_formula k
  optimum_certificate := wolfe_optimum_certificate k

end
end SPLP.Simplex
