/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalRunEncoding
import SPLP.SimplexIntegerDilation
import SPLP.SimplexWolfePrefix

namespace SPLP.Simplex
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
noncomputable section
open Encoding

/-- Polynomial encoding for every semantic scalar of the literal rational
simplex, from any input vertex and with all legal deletion conventions.
No selected trajectory, short-cycle or integer-input premise is imposed. -/
theorem wolfe_run_binary_encoding (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) :
    RunBinaryEncoded run (500000000*(k+1)^9) := by
  obtain ⟨D,hD,hDb,hverts⟩ := wolfe_integer_dilation k
  have hc : Fintype.card (Option (Coord k)) = 3*k+2 := by rw [Fintype.card_option,coord_card]
  have hOracle : ∀ y, IntegerVectorBound ((D : ℝ) • o y) (2^(5000*(k+1)^6)) := by
    intro y
    obtain ⟨j,hj⟩ := (ho y).1
    rw [← hj]
    exact hverts j
  have hA : 1 ≤ 5000*(k+1)^6 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (Nat.succ_ne_zero k)))
  have he := run.rational_binary_encoding (D := D) (A := 5000*(k+1)^6) (by rw [hc]; omega) hA hD hDb (hverts i) hOracle
  intro x hx
  obtain ⟨q,hq,hb⟩ := he x hx
  refine ⟨q,hq,hb.trans ?_⟩
  rw [hc]
  ring_nf
  omega

/-- Polynomial encoding for every semantic scalar of the literal rational
simplex, from any input vertex and with all legal deletion conventions.
No selected trajectory, short-cycle or integer-input premise is imposed. -/
theorem wolfe_run_fraction_encoding (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) {x : ℝ} (hx : RunScalar run x) :
    FractionBound x (2^(120000000*(k+1)^9)) := by
  obtain ⟨D,hD,hDb,hverts⟩ := wolfe_integer_dilation k
  have hc : Fintype.card (Option (Coord k)) = 3*k+2 := by rw [Fintype.card_option,coord_card]
  have hOracle : ∀ y, IntegerVectorBound ((D : ℝ) • o y) (2^(5000*(k+1)^6)) := by
    intro y
    obtain ⟨j,hj⟩ := (ho y).1
    rw [← hj]
    exact hverts j
  have hA : 1 ≤ 5000*(k+1)^6 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (Nat.succ_ne_zero k)))
  have he := run.rational_fraction_encoding (D := D) (A := 5000*(k+1)^6) (by rw [hc]; omega) hA hD hDb (hverts i) hOracle hx
  apply he.mono_two_pow
  rw [hc]
  ring_nf
  omega

end
end SPLP.Simplex
