/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedHeights

namespace SPLP.Counter
open Encoding RatioCertificate
noncomputable section

def AcceptedBitBound (b m B : ℕ) : Prop :=
  (∀ i, ∃ z : ℚ, (z : ℝ) = activeWeights 3 b m i ∧ componentBits z ≤ B) ∧
  (∀ r, ∃ z : ℚ, (z : ℝ) = closedPoint 3 b m r ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = ‖closedPoint 3 b m‖^2 ∧ componentBits z ≤ B) ∧
  (∀ i, ∃ z : ℚ, (z : ℝ) = inner ℝ (activeCorralVertices 3 b m i) (closedPoint 3 b m) ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m) ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = inner ℝ (supportColumn 3 b (entering b m)) (closedPoint 3 b m) ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = ‖closedPoint 3 b m‖^2 -
    inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m) ∧ componentBits z ≤ B)

theorem accepted_measurement_bits {b m B : ℕ} (hm : m < 2^b)
    (hH : acceptedHeight (prefixLength b m) (b+1) < 2^B) : AcceptedBitBound b m B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact componentBits_of_fractionBound (acceptedWeights_fractionBound hm i) hH
  · intro r
    exact componentBits_of_fractionBound (acceptedPoint_fractionBound hm r) hH
  · exact componentBits_of_fractionBound (acceptedNorm_fractionBound hm) hH
  · intro i
    exact componentBits_of_fractionBound (acceptedVertex_fractionBound hm i) hH
  · exact componentBits_of_fractionBound (acceptedOracle_fractionBound hm) hH
  · exact componentBits_of_fractionBound (acceptedColumn_fractionBound hm) hH
  · exact componentBits_of_fractionBound (acceptedGap_fractionBound hm) hH

theorem accepted_height8 (q : ℕ) (hq : 1 ≤ q) (hqk : q ≤ 8) : acceptedHeight q 8 < 2^102 := by
  interval_cases q <;>
    norm_num [acceptedHeight, acceptedDenominatorBound_formula, tailProduct, tailIndices,
      halfPrefix, halfPrefixSq, halfWidth, Finset.prod_Icc_succ_top,
      Finset.sum_Icc_succ_top, Finset.sum_range_succ]

theorem accepted_height12 (q : ℕ) (hq : 1 ≤ q) (hqk : q ≤ 12) : acceptedHeight q 12 < 2^227 := by
  interval_cases q <;>
    norm_num [acceptedHeight, acceptedDenominatorBound_formula, tailProduct, tailIndices,
      halfPrefix, halfPrefixSq, halfWidth, Finset.prod_Icc_succ_top,
      Finset.sum_Icc_succ_top, Finset.sum_range_succ]

theorem accepted_measurements8 {m : ℕ} (hm : m < 2^7) : AcceptedBitBound 7 m 102 :=
  accepted_measurement_bits hm (accepted_height8 _ (prefixLength_bounds hm).1 (prefixLength_bounds hm).2)

theorem accepted_measurements12 {m : ℕ} (hm : m < 2^11) : AcceptedBitBound 11 m 227 :=
  accepted_measurement_bits hm (accepted_height12 _ (prefixLength_bounds hm).1 (prefixLength_bounds hm).2)

end
end SPLP.Counter
