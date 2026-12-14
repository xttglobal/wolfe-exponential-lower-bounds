/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedMagnitudes

namespace SPLP.Counter
open Encoding
noncomputable section

def acceptedDenominatorBound (q k : ℕ) : ℕ := acceptedDenominator q k (tailIndices q k)
def acceptedHeight (q k : ℕ) : ℕ := (k+2*halfPrefix q)*acceptedDenominatorBound q k

theorem acceptedDenominator_le {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) : acceptedDenominator q k B ≤ acceptedDenominatorBound q k := by
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hB)

theorem acceptedDenominatorBound_formula (q k : ℕ) :
    acceptedDenominatorBound q k = (tailProduct q k)^2 + halfPrefixSq q *
      ∑ i ∈ tailIndices q k, (tailProduct q k / halfWidth i)^2 := by
  unfold acceptedDenominatorBound acceptedDenominator scaledSecond
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [tailProduct_factor hi, Nat.mul_div_cancel_left _ (halfWidth_pos i)]

theorem acceptedWeights_fractionBound {b m : ℕ} (hm : m < 2^b)
    (i : Option {j : Fin (b+1) // j ∈ corralIndices b m}) :
    FractionBound (activeWeights 3 b m i) (acceptedHeight (prefixLength b m) (b+1)) := by
  have hP := halfPrefix_pos (prefixLength_bounds hm).1
  have h := (activeWeights_integer_scaled hm i).fractionBound
    (Nat.mul_pos (by decide) (acceptedDenominator_pos _ _ _))
    (Nat.mul_le_mul_left 2 (acceptedDenominator_le (bitSet_subset_tail hm)))
    (M := 1) (by decide) (by simpa only [Nat.cast_one] using activeWeights_abs_le_one hm i)
  simp only [one_mul] at h
  exact h.mono (Nat.mul_le_mul_right _ (show 2 ≤ b+1+2*halfPrefix (prefixLength b m) by omega))

theorem acceptedPoint_fractionBound {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    FractionBound (closedPoint 3 b m r) (acceptedHeight (prefixLength b m) (b+1)) := by
  have h := (closedPoint_integer_scaled hm r).fractionBound (acceptedDenominator_pos _ _ _)
    (acceptedDenominator_le (bitSet_subset_tail hm)) (M := 1) (by decide)
    (by simpa only [Nat.cast_one] using closedPoint_abs_le_one hm r)
  simp only [one_mul] at h
  exact h.mono (Nat.le_mul_of_pos_left _ (by omega))

theorem acceptedNorm_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (‖closedPoint 3 b m‖^2) (acceptedHeight (prefixLength b m) (b+1)) := by
  have h := (accepted_norm_integer_scaled hm).fractionBound (acceptedDenominator_pos _ _ _)
    (acceptedDenominator_le (bitSet_subset_tail hm)) (by omega) (accepted_norm_abs_le hm)
  exact h.mono (Nat.mul_le_mul_right _ (by omega))

theorem acceptedKappa_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (kappa 3 (prefixLength b m) (bitSet b m))
      (acceptedHeight (prefixLength b m) (b+1)) := by
  have hP := halfPrefix_pos (prefixLength_bounds hm).1
  have h := (kappa_integer_scaled (bitSet_subset_tail hm)).fractionBound (acceptedDenominator_pos _ _ _)
    (acceptedDenominator_le (bitSet_subset_tail hm)) (by omega) (accepted_kappa_abs_le hm)
  exact h.mono (Nat.mul_le_mul_right _ (by omega))

theorem acceptedOracle_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m))
      (acceptedHeight (prefixLength b m) (b+1)) := by
  exact (accepted_oracle_inner_scaled hm).fractionBound (acceptedDenominator_pos _ _ _)
    (acceptedDenominator_le (bitSet_subset_tail hm)) (by omega) (accepted_oracle_inner_abs_le hm)

theorem acceptedVertex_fractionBound {b m : ℕ} (hm : m < 2^b)
    (i : Option {j : Fin (b+1) // j ∈ corralIndices b m}) :
    FractionBound (inner ℝ (activeCorralVertices 3 b m i) (closedPoint 3 b m))
      (acceptedHeight (prefixLength b m) (b+1)) := by
  rw [closedPoint_affine_inner (by norm_num) hm _ (mem_affineSpan ℝ (Set.mem_range_self i))]
  exact acceptedNorm_fractionBound hm

theorem acceptedColumn_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (inner ℝ (supportColumn 3 b (entering b m)) (closedPoint 3 b m))
      (acceptedHeight (prefixLength b m) (b+1)) := by
  rw [accepted_column_inner_eq hm]
  exact acceptedKappa_fractionBound hm

theorem acceptedGap_fractionBound {b m : ℕ} (hm : m < 2^b) :
    FractionBound (‖closedPoint 3 b m‖^2 -
      inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m))
      (acceptedHeight (prefixLength b m) (b+1)) := by
  rw [closedPoint_improving_gap (by norm_num) hm]
  exact acceptedKappa_fractionBound hm

end
end SPLP.Counter
