/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterProjectionHeights

namespace SPLP.Counter
open Encoding RatioCertificate
noncomputable section

/-- Four measured quantities of the enlarged affine projection, with the
literal real-valued construction and reduced rational component lengths. -/
def ProjectionBitBound (b m B : ℕ) : Prop :=
  (∀ i, ∃ z : ℚ, (z : ℝ) = projectedWeights 3 b m i ∧ componentBits z ≤ B) ∧
  (∀ r, ∃ z : ℚ, (z : ℝ) = projectedPoint 3 b m r ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = ‖projectedPoint 3 b m‖^2 ∧ componentBits z ≤ B) ∧
  (∀ i, ∃ z : ℚ, (z : ℝ) = inner ℝ (enlargedVertices 3 b m i) (projectedPoint 3 b m) ∧
    componentBits z ≤ B)

theorem projected_measurement_bits {b m B : ℕ} (hm : m < 2^b)
    (hw : projectedWeightHeight (b+1) < 2^B)
    (hc : projectedCoordinateHeight (b+1) < 2^B)
    (hn : projectedNormHeight (b+1) < 2^B) : ProjectionBitBound b m B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact componentBits_of_fractionBound (projectedWeights_fractionBound hm i) hw
  · intro r
    exact componentBits_of_fractionBound (projectedPoint_fractionBound hm r) hc
  · exact componentBits_of_fractionBound (projected_norm_fractionBound hm) hn
  · intro i
    exact componentBits_of_fractionBound (projected_inner_fractionBound hm i) hn

theorem projected_heights8 : projectedWeightHeight 8 < 2^105 ∧
    projectedCoordinateHeight 8 < 2^105 ∧ projectedNormHeight 8 < 2^105 := by
  norm_num [projectedWeightHeight, projectedCoordinateHeight, projectedNormHeight,
    prefixSquareNat, widthProduct, widthNat, Finset.sum_range_succ, Finset.prod_range_succ]

theorem projected_heights12 : projectedWeightHeight 12 < 2^241 ∧
    projectedCoordinateHeight 12 < 2^241 ∧ projectedNormHeight 12 < 2^241 := by
  norm_num [projectedWeightHeight, projectedCoordinateHeight, projectedNormHeight,
    prefixSquareNat, widthProduct, widthNat, Finset.sum_range_succ, Finset.prod_range_succ]

theorem projected_measurements8 {m : ℕ} (hm : m < 2^7) : ProjectionBitBound 7 m 105 :=
  projected_measurement_bits hm projected_heights8.1 projected_heights8.2.1 projected_heights8.2.2

theorem projected_measurements12 {m : ℕ} (hm : m < 2^11) : ProjectionBitBound 11 m 241 :=
  projected_measurement_bits hm projected_heights12.1 projected_heights12.2.1 projected_heights12.2.2

end
end SPLP.Counter
