/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterProjectionDenominators

namespace SPLP.Counter
open Encoding
noncomputable section

theorem widths_inv_abs_le_one (b : ℕ) (r : Fin (b+1)) : |(widths 3 b r)⁻¹| ≤ 1 := by
  have hp : 0 < widths 3 b r := width_pos (by norm_num) _
  have h1 : 1 ≤ widths 3 b r := by
    simp only [widths, width, le_add_iff_nonneg_right]
    positivity
  rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div]
  exact (div_le_one hp).mpr h1

theorem projectionScale_abs_le_one {b m : ℕ} (hm : m < 2^b) :
    |projectionScale 3 b m| ≤ 1 := by
  have hq := (prefixLength_bounds hm).1
  have hp : 0 < projectionScale 3 b m :=
    div_pos (prefixWidth_pos (by norm_num) (by omega))
      (prefixWidthSq_pos (by norm_num) (by omega))
  rw [abs_of_pos hp]
  exact (projectionScale_lt_one (by norm_num) hm).le

theorem insertionWeight_abs_le_one {b m : ℕ} (hm : m < 2^b) :
    |insertionWeight 3 b m| ≤ 1 := by
  rw [abs_of_pos (insertionWeight_pos (by norm_num) hm)]
  have hs := reciprocalSum_nonneg (by norm_num : (0 : ℝ) ≤ 3) (bitSet b m)
  have hp := projectionScale_lt_one (by norm_num : (3 : ℝ) ≤ 3) hm
  unfold insertionWeight
  linarith

theorem bitSet_card_le (b m : ℕ) : (bitSet b m).card ≤ b+1 := by
  calc
    _ ≤ (ones b m).card := Finset.card_image_le
    _ ≤ b+1 := by simpa using Finset.card_le_univ (ones b m)

theorem reciprocalSum_abs_le_dimension {b m : ℕ} (B : Finset ℕ)
    (hB : B ⊆ bitSet b m) : |reciprocalSum 3 B| ≤ (b+1 : ℕ) := by
  have hc : B.card ≤ b+1 := (Finset.card_le_card hB).trans (bitSet_card_le b m)
  have hs := abs_sum_le_card_mul B (M := (1 : ℝ)) (x := fun i => (width 3 i)⁻¹) (by
    intro i hi
    have hp := width_pos (by norm_num : (0 : ℝ) ≤ 3) i
    rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div]
    apply (div_le_one hp).mpr
    simp only [width, le_add_iff_nonneg_right]
    positivity)
  have hcR : (B.card : ℝ) ≤ (b+1 : ℕ) := by exact_mod_cast hc
  change |∑ i ∈ B, (width 3 i)⁻¹| ≤ (b+1 : ℕ)
  exact hs.trans (by simpa only [mul_one] using hcR)

theorem projectedZero_abs_le {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    |projectedZero 3 b m r| ≤ (b+3 : ℕ) := by
  have h1 := widths_inv_abs_le_one b r
  have h2 := insertionWeight_abs_le_one hm
  have h3 := reciprocalSum_abs_le_dimension ((bitSet b m).filter (fun i => r.val+1 < i))
    (Finset.filter_subset _ _)
  have ha := abs_sub ((widths 3 b r)⁻¹) (insertionWeight 3 b m)
  have hb := abs_sub ((widths 3 b r)⁻¹-insertionWeight 3 b m)
    (reciprocalSum 3 ((bitSet b m).filter (fun i => r.val+1 < i)))
  unfold projectedZero
  push_cast at *
  linarith

theorem projectedOne_abs_le {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    |projectedOne 3 b m r| ≤ ((b+3)^2 : ℕ) := by
  have hc : (zeroBlock b m r).card ≤ b+1 := by simpa using Finset.card_le_univ (zeroBlock b m r)
  have hcR : ((zeroBlock b m r).card : ℝ) ≤ (b+1 : ℕ) := by exact_mod_cast hc
  have hs := abs_sum_le_card_mul (zeroBlock b m r) (fun j _ => projectedZero_abs_le hm j)
  have hs' : |∑ j ∈ zeroBlock b m r, projectedZero 3 b m j| ≤ (b+1 : ℕ)*(b+3 : ℕ) :=
    hs.trans (mul_le_mul_of_nonneg_right hcR (by positivity))
  have h1 := widths_inv_abs_le_one b r
  have h2 := abs_sub ((widths 3 b r)⁻¹) (∑ j ∈ zeroBlock b m r, projectedZero 3 b m j)
  unfold projectedOne
  push_cast at *
  nlinarith

theorem projectedWeights_abs_le {b m : ℕ} (hm : m < 2^b)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    |projectedWeights 3 b m i| ≤ ((b+3)^2 : ℕ) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rcases i with _ | (_ | j)
  · have h := insertionWeight_abs_le_one hm
    change |insertionWeight 3 b m| ≤ _
    push_cast at *
    nlinarith
  · have h := projectionScale_abs_le_one hm
    have ha := abs_sub (1 : ℝ) (projectionScale 3 b m)
    change |1-projectionScale 3 b m| ≤ _
    norm_num only [abs_one] at ha
    push_cast at *
    nlinarith
  · change |if j.val ∈ ones b m then _ else _| ≤ _
    split_ifs
    · exact projectedOne_abs_le hm j.val
    · have h := projectedZero_abs_le hm j.val
      push_cast at *
      nlinarith

theorem projectedPoint_abs_le {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    |projectedPoint 3 b m r| ≤ (1+widthNat (b+1) : ℕ) := by
  change |if r.val < prefixLength b m then _ else 0| ≤ _
  split_ifs
  · have hs := projectionScale_abs_le_one hm
    have hw : 0 ≤ widths 3 b r := (width_pos (by norm_num) _).le
    have hwle : widths 3 b r ≤ widthNat (b+1) := by
      rw [widthNat_cast]
      exact width_mono (by norm_num) (Nat.succ_le_of_lt r.isLt)
    have ha := abs_sub (1 : ℝ) (widths 3 b r*projectionScale 3 b m)
    rw [abs_one, abs_mul, abs_of_nonneg hw] at ha
    have hb := mul_le_mul_of_nonneg_left hs hw
    push_cast
    linarith
  · simp only [abs_zero]
    positivity

theorem projected_norm_sq_sum (b m : ℕ) :
    ‖projectedPoint 3 b m‖^2 = ∑ r : Fin (b+1), (projectedPoint 3 b m r)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]

theorem projected_norm_scaled (b m : ℕ) :
    IntegerScaled ((prefixSquareNat (prefixLength b m))^2) (‖projectedPoint 3 b m‖^2) := by
  rw [projected_norm_sq_sum]
  apply IntegerScaled.sum
  intro r _
  simpa only [pow_two] using (projectedPoint_scaled b m r).mul (projectedPoint_scaled b m r)

theorem projected_norm_abs_le {b m : ℕ} (hm : m < 2^b) :
    |‖projectedPoint 3 b m‖^2| ≤ ((b+1)*(1+widthNat (b+1))^2 : ℕ) := by
  rw [abs_of_nonneg (sq_nonneg _), projected_norm_sq_sum]
  calc
    _ ≤ ∑ _r : Fin (b+1), ((1+widthNat (b+1) : ℕ) : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro r _
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (1+widthNat (b+1) : ℕ) by positivity)]
      exact projectedPoint_abs_le hm r
    _ = _ := by simp

def projectedWeightHeight (k : ℕ) : ℕ := (k+2)^2*(prefixSquareNat k*widthProduct k)
def projectedCoordinateHeight (k : ℕ) : ℕ := (1+widthNat k)*prefixSquareNat k
def projectedNormHeight (k : ℕ) : ℕ := (k*(1+widthNat k)^2)*(prefixSquareNat k)^2

theorem projectedWeights_fractionBound {b m : ℕ} (hm : m < 2^b)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    FractionBound (projectedWeights 3 b m i) (projectedWeightHeight (b+1)) := by
  have hq := prefixLength_bounds hm
  have hd : 0 < projectionDenominator b m :=
    Nat.mul_pos (prefixSquareNat_pos hq.1) (widthProduct_pos _)
  have hle : projectionDenominator b m ≤ prefixSquareNat (b+1)*widthProduct (b+1) :=
    Nat.mul_le_mul_right _ (prefixSquareNat_mono hq.2)
  exact (projectedWeights_scaled b m i).fractionBound hd hle (one_le_pow₀ (by omega))
    (projectedWeights_abs_le hm i)

theorem projectedPoint_fractionBound {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    FractionBound (projectedPoint 3 b m r) (projectedCoordinateHeight (b+1)) := by
  have hq := prefixLength_bounds hm
  exact (projectedPoint_scaled b m r).fractionBound (prefixSquareNat_pos hq.1)
    (prefixSquareNat_mono hq.2) (by omega) (projectedPoint_abs_le hm r)

theorem projected_norm_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (‖projectedPoint 3 b m‖^2) (projectedNormHeight (b+1)) := by
  have hq := prefixLength_bounds hm
  exact (projected_norm_scaled b m).fractionBound (Nat.pow_pos (prefixSquareNat_pos hq.1))
    (Nat.pow_le_pow_left (prefixSquareNat_mono hq.2) 2)
    (by
      have hp : 0 < (b+1)*(1+widthNat (b+1))^2 := by positivity
      omega)
    (projected_norm_abs_le hm)

theorem projected_inner_fractionBound {b m : ℕ} (hm : m < 2^b)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    FractionBound (inner ℝ (enlargedVertices 3 b m i) (projectedPoint 3 b m))
      (projectedNormHeight (b+1)) := by
  rw [projected_affine_inner (by norm_num) hm _ (mem_affineSpan ℝ (Set.mem_range_self i))]
  exact projected_norm_fractionBound hm

end
end SPLP.Counter
