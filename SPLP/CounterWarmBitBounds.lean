/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterWarmPoint
import SPLP.CounterAcceptedBitBounds

namespace SPLP.Counter
open Encoding RatioCertificate
noncomputable section

theorem correctedWeights_abs_le_one {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    |correctedWeights 3 b m (correctionRatio 3 b m ν.val) i| ≤ 1 := by
  have hθ := correctionRatio_bounds (c := 3) (by norm_num) hm ν.property hνB
  have hn := correction_feasible_until_ratio (c := 3) (by norm_num) hm ν hνB hmax hθ.1.le le_rfl
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hn j) (Finset.mem_univ i)
  rw [correctedWeights_sum 3 hm] at h
  rwa [abs_of_nonneg (hn i)]

theorem correctedWeights_fractionBound {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    FractionBound (correctedWeights 3 b m (correctionRatio 3 b m ν.val) i)
      (acceptedHeight (prefixLength b m) (b+1)) := by
  simpa only [one_mul] using (correctedWeights_integer_scaled hm ν hνB i).fractionBound
    (correctedDenominator_pos b m ν.val) (correctedDenominator_le_height hm ν.property hνB)
    (M := 1) le_rfl (by simpa only [Nat.cast_one] using correctedWeights_abs_le_one hm ν hνB hmax i)

theorem correctedPoint_fractionBound {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (r : Fin (b+1)) :
    FractionBound (correctedPoint b m (correctionRatio 3 b m ν.val) r)
      (acceptedHeight (prefixLength b m) (b+1)) := by
  simpa only [one_mul] using (correctedPoint_integer_scaled hm ν hνB r).fractionBound
    (correctedDenominator_pos b m ν.val) (correctedDenominator_le_height hm ν.property hνB)
    (M := 1) le_rfl (by simpa only [Nat.cast_one] using correctedPoint_abs_le_one hm ν hνB r)

def CorrectedWarmBitBound (b m : ℕ) (ν : Fin (b+1)) (B : ℕ) : Prop :=
  (∀ i, ∃ z : ℚ, (z : ℝ) = correctedWeights 3 b m (correctionRatio 3 b m ν) i ∧ componentBits z ≤ B) ∧
  (∀ r, ∃ z : ℚ, (z : ℝ) = correctedPoint b m (correctionRatio 3 b m ν) r ∧ componentBits z ≤ B)

theorem corrected_warm_measurement_bits {b m B : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (hmax : ∀ j ∈ corralIndices b m, j ∉ ones b m → j ≤ ν.val)
    (hH : acceptedHeight (prefixLength b m) (b+1) < 2^B) : CorrectedWarmBitBound b m ν.val B := by
  constructor
  · intro i
    exact componentBits_of_fractionBound (correctedWeights_fractionBound hm ν hνB hmax i) hH
  · intro r
    exact componentBits_of_fractionBound (correctedPoint_fractionBound hm ν hνB r) hH

theorem corrected_warm_measurements8 {m : ℕ} (hm : m < 2^7)
    (ν : {j : Fin 8 // j ∈ corralIndices 7 m}) (hνB : ν.val ∉ ones 7 m)
    (hmax : ∀ j ∈ corralIndices 7 m, j ∉ ones 7 m → j ≤ ν.val) :
    CorrectedWarmBitBound 7 m ν.val 102 :=
  corrected_warm_measurement_bits hm ν hνB hmax
    (accepted_height8 _ (prefixLength_bounds hm).1 (prefixLength_bounds hm).2)

theorem corrected_warm_measurements12 {m : ℕ} (hm : m < 2^11)
    (ν : {j : Fin 12 // j ∈ corralIndices 11 m}) (hνB : ν.val ∉ ones 11 m)
    (hmax : ∀ j ∈ corralIndices 11 m, j ∉ ones 11 m → j ≤ ν.val) :
    CorrectedWarmBitBound 11 m ν.val 227 :=
  corrected_warm_measurement_bits hm ν hνB hmax
    (accepted_height12 _ (prefixLength_bounds hm).1 (prefixLength_bounds hm).2)

end
end SPLP.Counter
