/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FinitePriceScan
import SPLP.SimplexOracleRegisters
import SPLP.SimplexCycleOperations

namespace SPLP.Simplex
noncomputable section
open Encoding

theorem wolfe_scan_oracle_spec (k : ℕ) (first : Option (Coord k)) :
    IsVertexLinopt (wolfeVertices k) (PriceScan.oracle (wolfeVertices k) first) :=
  PriceScan.oracle_spec _ _

/-- Every subtraction executed by the finite price-table scan is one of
the bounded oracle registers, regardless of the order of the candidates. -/
theorem wolfe_scan_trace_bits (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m ≤ N)
    (first : Option (Coord k)) (candidates : List (Option (Coord k)))
    {x : ℝ} (hx : x ∈ PriceScan.trace (fun j => inner ℝ (wolfeVertices k j) (run.point m)) first candidates) :
    ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3 := by
  obtain ⟨j,l,rfl⟩ := PriceScan.trace_register _ _ _ hx
  exact wolfe_oracle_register_bits k ho i run m hm (.comparison j l)

theorem wolfe_initial_scan_trace_bits (k : ℕ)
    (first : Option (Coord k)) (candidates : List (Option (Coord k)))
    {x : ℝ} (hx : x ∈ PriceScan.trace (fun j => ‖wolfeVertices k j‖^2) first candidates) :
    ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3 := by
  obtain ⟨j,l,rfl⟩ := PriceScan.trace_register _ _ _ hx
  have hh := ((wolfe_input_norm_fraction k j).sub_two_pow (wolfe_input_norm_fraction k l)).mono_two_pow
    (b := 2000000000*(k+1)^10) (by ring_nf; omega)
  simpa only [← Nat.mul_assoc] using hh.bits_two_pow

/-- The scan contribution used in the cycle cost is its proved trace
length. Dot products use a product and an addition per coordinate. -/
theorem wolfe_scan_operations (k : ℕ) (first : Option (Coord k))
    (y : EuclideanSpace ℝ (Option (Coord k))) :
    2*(3*k+2)*(3*k+2)+
      (PriceScan.trace (fun j => inner ℝ (wolfeVertices k j) y) first Finset.univ.toList).length+
      2*(3*k+2)+1=oracleOperations (3*k+2) (3*k+2) := by
  rw [PriceScan.trace_length,Finset.length_toList,Finset.card_univ,Fintype.card_option,coord_card]
  rfl

end
end SPLP.Simplex
