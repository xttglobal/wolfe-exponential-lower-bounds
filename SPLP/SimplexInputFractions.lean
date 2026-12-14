/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexAnchorInput
import SPLP.BinaryFractionBounds

namespace SPLP.Simplex
noncomputable section
open Encoding

theorem inputDenom_le_inputHeight (k : ℕ) : inputDenom k ≤ inputHeight k := by
  apply (inputDenom_le_power k).trans
  apply Nat.pow_le_pow_right (by decide)
  have hk : k ≤ k^2 := by nlinarith
  change 3*k^2+k+1 ≤ 6*k^2+4
  omega

/-- Each exact unscaled lifted input coordinate has quadratic-size
integer numerator and denominator, with the printed common denominator. -/
theorem lifted_coordinate_fraction (k : ℕ) (i : Option (Coord k)) (j : Coord k) :
    FractionBound (Lift.column (vertices k j) i) (2^(6*k^2+4)) := by
  refine ⟨clearedColumn k i j,inputDenom k,inputDenom_pos k,
    (clearedColumn_le k i j).trans (anchorHeight_le_inputHeight k),inputDenom_le_inputHeight k,?_⟩
  apply (eq_div_iff (by exact_mod_cast (inputDenom_pos k).ne' : (inputDenom k : ℝ) ≠ 0)).mpr
  rw [clearedColumn_eq]
  ring

theorem target_coordinate_fraction (k : ℕ) (i : Option (Coord k)) :
    FractionBound (Lift.target (ι := Coord k) i) (2^0) := by
  cases i with
  | none => simpa [Lift.target, Lift.attach] using FractionBound.nat_two_pow 1 0 (by norm_num)
  | some i => simpa [Lift.target, Lift.attach] using FractionBound.nat_two_pow 0 0 (by norm_num)

theorem eta_fraction (j : ℕ) : FractionBound (eta j) (2^(100*j^4)) := by
  have hp := FractionBound.nat_two_pow (2^(100*j^4)) (100*j^4) le_rfl
  have he : ((2^(100*j^4) : ℕ) : ℝ) = (2:ℝ)^(100*j^4) := by norm_cast
  rw [he] at hp
  exact hp.inv (by positivity)

/-- The bound includes the base case and every printed 2/5 scale. -/
theorem nnlsWeight_fraction (k : ℕ) (i : Coord k) :
    FractionBound (nnlsWeight k i) (2^(100*k^4+3)) := by
  rcases i with _ | ⟨j,t⟩
  · simpa only [nnlsWeight_base, Nat.cast_one] using
      (FractionBound.nat_two_pow 1 0 (by norm_num)).mono_two_pow (b := 100*k^4+3) (by omega)
  · have hj : 100*(j.val+1)^4 ≤ 100*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hη := (eta_fraction (j.val+1)).mono_two_pow hj
    change FractionBound (if t=0 then eta (j.val+1) else (2/5:ℝ)*eta (j.val+1)) _
    split_ifs
    · exact hη.mono_two_pow (by omega)
    · have hc : FractionBound (2/5 : ℝ) (2^3) := ⟨2,5,by norm_num,by norm_num,by norm_num,by norm_num⟩
      simpa only [Nat.add_comm] using hc.mul_two_pow hη

theorem anchorMinWeight_fraction (k : ℕ) : FractionBound (anchorMinWeight k) (2^(100*k^4+3)) := by
  obtain ⟨i,hi⟩ := anchorMinWeight_attained k
  rw [hi]
  exact nnlsWeight_fraction k i

def anchorMinorNat (k : ℕ) : ℕ := Encoding.minorBound (3*k+2) (3*k+1) (anchorHeight k)

theorem anchorMinorNat_cast (k : ℕ) : (anchorMinorNat k : ℝ) = anchorMinorBound k := by
  simp only [anchorMinorNat,Encoding.minorBound,anchorMinorBound,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_ofNat]

theorem anchorMinorNat_le_power (k : ℕ) : anchorMinorNat k ≤ 2^(64*(k+1)^3) := by
  have hheight : anchorMinorNat k ≤ Encoding.minorBound (3*k+2) (3*k+1) (inputHeight k) := by
    unfold anchorMinorNat Encoding.minorBound
    gcongr
    exact anchorHeight_le_inputHeight k
  apply hheight.trans
  apply le_trans _ (simplex_minor_denominator_bound k)
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (inputDenom_pos k))

theorem anchorMinorBound_fraction (k : ℕ) : FractionBound (anchorMinorBound k) (2^(64*(k+1)^3)) := by
  rw [← anchorMinorNat_cast]
  exact FractionBound.nat_two_pow _ _ (anchorMinorNat_le_power k)

def radiusExponent (k : ℕ) : ℕ := 100*k^4+64*(k+1)^3+2*k+6

/-- The exact printed radius, not an upper-bound replacement, is a
rational of quartic encoding height. -/
theorem anchorRadius_fraction (k : ℕ) : FractionBound (anchorRadius k) (2^(radiusExponent k)) := by
  have hn : 3*k+1 ≤ 2^(2*k+1) := (by omega : 3*k+1 ≤ 3*k+2).trans (lifted_dimension_le_power k)
  have hn' := FractionBound.nat_two_pow (3*k+1) (2*k+1) hn
  have hb := hn'.mul_two_pow (anchorMinorBound_fraction k)
  have hd := hb.div_two_pow (anchorMinWeight_fraction k) (anchorMinWeight_pos k).ne'
  have h1 : FractionBound (1 : ℝ) (2^0) := by
    simpa only [Nat.cast_one] using FractionBound.nat_two_pow 1 0 (by norm_num)
  have h2 : FractionBound (2 : ℝ) (2^1) := FractionBound.nat_two_pow 2 1 (by norm_num)
  have hr := h2.mul_two_pow (h1.add_two_pow hd)
  have he : 1+(0+((2*k+1+64*(k+1)^3)+(100*k^4+3))+1) = radiusExponent k := by
    unfold radiusExponent; omega
  rw [he] at hr
  convert hr using 1
  unfold anchorRadius anchorCoefficientBound
  push_cast
  ring

end
end SPLP.Simplex
