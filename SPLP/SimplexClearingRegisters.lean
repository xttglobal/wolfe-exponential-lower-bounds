/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.DenominatorClearingRegisters
import SPLP.SimplexIntegerDilation

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- The preprocessing data describe the literal input fractions and the
actual product producing the solver's common denominator. -/
def ClearingCertificate (k D : ℕ) : Prop :=
  ∃ (a : (Option (Coord k) × Option (Coord k)) → ℤ)
    (d : (Option (Coord k) × Option (Coord k)) → ℕ),
    (∀ ij, 0 < d ij) ∧ (∀ ij, (a ij).natAbs ≤ 2^(400*(k+1)^4)) ∧
    (∀ ij, d ij ≤ 2^(400*(k+1)^4)) ∧
    (∀ ij, wolfeVertices k ij.1 ij.2=(a ij : ℝ)/d ij) ∧
    D=clearingDenominator d ∧
    (∀ z, ClearingRegister a d z → rationalBits (z : ℚ) ≤ 5000*(k+1)^6+3) ∧
    clearingOperations ((3*k+2)^2) ≤ 200*(k+1)^4

/-- Denominator clearing is polynomial in both arithmetic work and every
intermediate register, with the same integer dilation later used by the solver. -/
theorem wolfe_integer_dilation_with_registers (k : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧
      (∀ i, IntegerVectorBound ((D : ℝ) • wolfeVertices k i) (2^(5000*(k+1)^6))) ∧
      ClearingCertificate k D := by
  let κ := Option (Coord k) × Option (Coord k)
  have hfrac (ij : κ) := wolfe_coordinate_fraction k ij.1 ij.2
  choose a d hd ha hdb he using hfrac
  let D := clearingDenominator d
  have hcard : Fintype.card κ=(3*k+2)^2 := by
    dsimp [κ]
    rw [Fintype.card_prod,Fintype.card_option,coord_card]
    ring
  have hL : 400*(k+1)^4*(Fintype.card κ+1) ≤ 5000*(k+1)^6 := by
    rw [hcard];ring_nf;omega
  have hb (z : ℤ) (hz : ClearingRegister a d z) : z.natAbs ≤ 2^(5000*(k+1)^6) := by
    have hh := clearing_register_bound a d (Nat.one_le_two_pow) ha hdb hz
    rw [← pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_right (by decide) hL)
  have hDpos : 0 < D := clearing_denominator_pos d hd
  have hDb : D ≤ 2^(5000*(k+1)^6) := by
    simpa only [D,clearingDenominator,Int.natAbs_natCast] using
      hb _ (.product Finset.univ)
  refine ⟨D,hDpos,hDb,?_,a,d,hd,ha,hdb,he,rfl,?_,?_⟩
  · intro i
    refine ⟨fun j => clearedNumerator a d (i,j),fun j => ⟨?_,?_⟩⟩
    · exact hb _ (.scaled (i,j) (Finset.univ.erase (i,j)))
    · exact cleared_numerator_eq a d hd (fun ij : κ => wolfeVertices k ij.1 ij.2) he (i,j)
  · intro z hz
    exact (clearing_register_bits a d _ ha hdb hz).trans (by omega)
  · unfold clearingOperations
    ring_nf
    omega

end
end SPLP.Simplex
