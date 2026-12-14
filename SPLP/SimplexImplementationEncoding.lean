/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexComputedImplementation

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- Implementation coverage on the literal input. The major certificate
includes preprocessing, exact input matrices, both solver phases and every
executed ratio/update result. Oracle registers include partial sums and the
final stopping call; initialization has its own finite scan trace. -/
structure ImplementationEncoded (k : ℕ) : Prop where
  major : ∃ (D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k)),
    0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧ ClearingCertificate k D ∧
    ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
      IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
      (m : ℕ), m < N → MajorRoutineRealizes k D c run m
  oracle : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
      (m : ℕ), m ≤ N → ∀ x, OracleRegister k (run.point m) x →
      ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3
  initial : ∀ (first : Option (Coord k)) (candidates : List (Option (Coord k)))
    (x : ℝ), x ∈ PriceScan.trace (fun j => ‖wolfeVertices k j‖^2) first candidates →
      ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3
  entering : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
      (m : ℕ), m < N → ∀ first,
      PriceScan.oracle (wolfeVertices k) first (run.point m)=o (run.point m)
  terminal : ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
    IsVertexLinopt (wolfeVertices k) o →
    ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N) (first : Option (Coord k)),
      ‖run.point N‖^2 ≤ inner ℝ (PriceScan.oracle (wolfeVertices k) first (run.point N)) (run.point N)

theorem wolfe_implementation_encoded (k : ℕ) : ImplementationEncoded k where
  major := wolfe_computed_implementation k
  oracle := by
    intro o ho i N run m hm x hx
    exact wolfe_oracle_register_bits k ho i run m hm hx
  initial := by
    intro first candidates x hx
    exact wolfe_initial_scan_trace_bits k first candidates hx
  entering := by
    intro o ho i N run m hm first
    exact wolfe_scan_matches_entering k ho i run m hm first
  terminal := by
    intro o ho i N run first
    exact wolfe_scan_terminal k ho i run first

end
end SPLP.Simplex
