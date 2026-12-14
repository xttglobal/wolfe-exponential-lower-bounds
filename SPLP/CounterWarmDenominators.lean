/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterWarmScalars

namespace SPLP.Counter
open Encoding
noncomputable section

theorem mixedMass_integer_scaled {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hνB : ν ∉ ones b m) {i : ℕ} (hi : i ∈ warmIndexSet b m ν) :
    IntegerScaled (correctedDenominator b m ν)
      (mixedMass b m (correctionRatio 3 b m ν) i) := by
  rw [mixedMass, mixedKappa_half_formula hm hνB]
  exact HalfProduct.warm_mass_scaled hi (halfWidth_pos _)

theorem mixedTail_integer_scaled {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hνB : ν ∉ ones b m) (r : ℕ) :
    IntegerScaled (correctedDenominator b m ν)
      (mixedTail b m (correctionRatio 3 b m ν) r) := by
  exact IntegerScaled.sum _ (fun i hi => mixedMass_integer_scaled hm hνB
    (bitSet_subset_warm hm hνB (Finset.mem_filter.mp hi).1))

theorem mixedZero_selected_eq_zero {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m) :
    mixedZero b m (correctionRatio 3 b m ν.val) ν.val = 0 := by
  rw [← corrected_zero_formula b m _ ν hνB]
  exact correctedWeights_zero_at_ratio (by norm_num) hm ν hνB

theorem mixedEntering_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m) :
    IntegerScaled (correctedDenominator b m ν.val)
      (correctionRatio 3 b m ν.val*insertionWeight 3 b m) := by
  have hz := mixedZero_selected_eq_zero hm ν hνB
  unfold mixedZero at hz
  have heq : correctionRatio 3 b m ν.val*insertionWeight 3 b m =
      (widths 3 b ν.val)⁻¹-mixedTail b m (correctionRatio 3 b m ν.val) (ν.val.val+1) := by
    linarith
  have hd : 2*halfWidth (ν.val.val+1) ∣ correctedDenominator b m ν.val :=
    dvd_mul_right _ _
  have hi := IntegerScaled.inv_of_dvd (Nat.mul_pos (by decide) (halfWidth_pos _)) hd
  have hi' : IntegerScaled (correctedDenominator b m ν.val) ((widths 3 b ν.val)⁻¹) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ← width_half_cast, widths] using hi
  rw [heq]
  exact hi'.sub (mixedTail_integer_scaled hm hνB _)

theorem mixedZero_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    {r : Fin (b+1)} (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    IntegerScaled (correctedDenominator b m ν.val)
      (mixedZero b m (correctionRatio 3 b m ν.val) r) := by
  by_cases heq : r = ν.val
  · rw [heq, mixedZero_selected_eq_zero hm ν hνB]
    exact IntegerScaled.zero _
  have hrq := (Finset.mem_filter.mp hr).2
  have hrS : r.val+1 ∈ warmIndexSet b m ν.val := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt r.isLt⟩⟩
    intro h
    exact heq (Fin.ext (by omega))
  have hrR : r.val+1 ∉ warmPrefixSet b m ν.val := by
    intro h
    exact one_index_not_mem hrB (Finset.mem_filter.mp h).1
  have hi := HalfProduct.inactive_inv_scaled (e := halfWidth (ν.val.val+1))
    (Q := halfPrefixSq (prefixLength b m)) hrS hrR
  exact (hi.sub (mixedEntering_integer_scaled hm ν hνB)).sub (mixedTail_integer_scaled hm hνB _)

theorem correctedOld_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (j : {j : Fin (b+1) // j ∈ corralIndices b m}) :
    IntegerScaled (correctedDenominator b m ν.val)
      (correctedWeights 3 b m (correctionRatio 3 b m ν.val) (some (some j))) := by
  by_cases hj : j.val ∈ ones b m
  · rw [corrected_one_formula b m _ j hj]
    apply (mixedMass_integer_scaled hm hνB
      (bitSet_subset_warm hm hνB (Finset.mem_image.mpr ⟨j.val,hj,rfl⟩))).sub
    exact IntegerScaled.sum _ (fun r hr => mixedZero_integer_scaled hm ν hνB
      (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2.1).2.2)
  · rw [corrected_zero_formula b m _ j hj]
    exact mixedZero_integer_scaled hm ν hνB j.property hj

theorem correctedWeights_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    IntegerScaled (correctedDenominator b m ν.val)
      (correctedWeights 3 b m (correctionRatio 3 b m ν.val) i) := by
  have he : IntegerScaled (correctedDenominator b m ν.val)
      (correctedWeights 3 b m (correctionRatio 3 b m ν.val) none) := by
    simpa only [correctedWeights, warmWeights, projectedWeights, Option.elim_none,
      mul_zero, zero_add] using mixedEntering_integer_scaled hm ν hνB
  rcases i with _ | (_ | j)
  · exact he
  · have hs := correctedWeights_sum 3 hm (correctionRatio 3 b m ν.val)
    rw [Fintype.sum_option, Fintype.sum_option] at hs
    have heq : correctedWeights 3 b m (correctionRatio 3 b m ν.val) (some none) =
        1-correctedWeights 3 b m (correctionRatio 3 b m ν.val) none-
          ∑ j, correctedWeights 3 b m (correctionRatio 3 b m ν.val) (some (some j)) := by
      linarith
    rw [heq]
    exact ((IntegerScaled.one _).sub he).sub
      (IntegerScaled.sum _ (fun j _ => correctedOld_integer_scaled hm ν hνB j))
  · exact correctedOld_integer_scaled hm ν hνB j

end
end SPLP.Counter
