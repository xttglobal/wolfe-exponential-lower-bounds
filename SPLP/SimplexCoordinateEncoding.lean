/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexInputFractions
import SPLP.SimplexAnchorGeometry

namespace SPLP.Simplex
noncomputable section
open Encoding

/-- Quartic height for each coordinate of the literal simplex input. -/
theorem wolfe_coordinate_fraction (k : ℕ) (i j : Option (Coord k)) :
    FractionBound (wolfeVertices k i j) (2^(400*(k+1)^4)) := by
  cases i with
  | none =>
    have h := (target_coordinate_fraction k j).neg
    apply h.mono_two_pow (by omega)
  | some i =>
    have h := ((anchorRadius_fraction k).mul_two_pow
      ((nnlsWeight_fraction k i).mul_two_pow (lifted_coordinate_fraction k j i))).sub_two_pow
      (target_coordinate_fraction k j)
    have he : radiusExponent k + (100*k^4+3+(6*k^2+4)) + 0 + 1 ≤ 400*(k+1)^4 := by
      unfold radiusExponent
      ring_nf
      omega
    have hh := h.mono_two_pow he
    simpa only [wolfeVertices, Anchor.vertices, nnlsColumns, Diagonal.columns,
      Function.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hh

/-- Numerators and denominators are measured after rational reduction. -/
theorem wolfe_coordinate_bits (k : ℕ) (i j : Option (Coord k)) :
    ∃ q : ℚ, (q : ℝ) = wolfeVertices k i j ∧ rationalBits q ≤ 1600*(k+1)^4+3 := by
  simpa only [show 4*400=1600 from rfl, ← Nat.mul_assoc] using
    (wolfe_coordinate_fraction k i j).bits_two_pow

/-- A simultaneous rational representation of every printed input point,
with both per-coordinate and whole-input bounds. This is an existence
certificate; efficient evaluation of the construction is a separate claim. -/
theorem wolfe_rational_input (k : ℕ) :
    ∃ Q : Option (Coord k) → Option (Coord k) → ℚ,
      (∀ i j, (Q i j : ℝ) = wolfeVertices k i j) ∧
      (∀ i j, rationalBits (Q i j) ≤ 1600*(k+1)^4+3) ∧
      (∑ i, ∑ j, rationalBits (Q i j)) ≤ 15000*(k+1)^6 := by
  classical
  choose Q hQ hbits using wolfe_coordinate_bits k
  refine ⟨Q,hQ,hbits,?_⟩
  have hc : Fintype.card (Option (Coord k)) = 3*k+2 := by
    rw [Fintype.card_option,coord_card]
  have hs : (∑ i, ∑ j, rationalBits (Q i j)) ≤ (3*k+2)^2*(1600*(k+1)^4+3) := by
    calc
      _ ≤ ∑ _i : Option (Coord k), ∑ _j : Option (Coord k), (1600*(k+1)^4+3) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hbits i j))
      _ = _ := by simp [hc]; ring
  apply hs.trans
  have hdim : 3*k+2 ≤ 3*(k+1) := by omega
  have hpos : 1 ≤ (k+1)^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb : 1600*(k+1)^4+3 ≤ 1603*(k+1)^4 := by omega
  calc
    _ ≤ (3*(k+1))^2*(1603*(k+1)^4) := Nat.mul_le_mul (Nat.pow_le_pow_left hdim 2) hb
    _ = 14427*(k+1)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end
end SPLP.Simplex
