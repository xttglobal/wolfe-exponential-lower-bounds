/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.HalfProductErasureBound
import SPLP.CounterRatioSplit

namespace SPLP.Counter
open Encoding
noncomputable section

def mixedKappa (b m : ℕ) (θ : ℝ) : ℝ := (1-θ)*kappa 3 (prefixLength b m) (bitSet b m)
def mixedMass (b m : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  (width 3 r)⁻¹+mixedKappa b m θ/(width 3 r)^2
def mixedTail (b m : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ (bitSet b m).filter (r < ·), mixedMass b m θ i
def mixedZero (b m : ℕ) (θ : ℝ) (r : Fin (b+1)) : ℝ :=
  (widths 3 b r)⁻¹-θ*insertionWeight 3 b m-mixedTail b m θ (r.val+1)
def warmIndexSet (b m : ℕ) (ν : Fin (b+1)) : Finset ℕ :=
  (tailIndices (prefixLength b m) (b+1)).erase (ν.val+1)
def warmPrefixSet (b m : ℕ) (ν : Fin (b+1)) : Finset ℕ :=
  (bitSet b m).filter (· ≤ ν.val+1)
def correctedDenominator (b m : ℕ) (ν : Fin (b+1)) : ℕ :=
  HalfProduct.warmDenominator (warmIndexSet b m ν) (warmPrefixSet b m ν)
    (halfPrefixSq (prefixLength b m)) (halfWidth (ν.val+1))

theorem one_index_not_mem {b m : ℕ} {r : Fin (b+1)} (hr : r ∉ ones b m) :
    r.val+1 ∉ bitSet b m := by
  rintro hi
  obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
  have hji : j = r := Fin.ext (by omega)
  exact hr (hji ▸ hj)

theorem bitSet_subset_warm {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hν : ν ∉ ones b m) : bitSet b m ⊆ warmIndexSet b m ν := by
  intro i hi
  refine Finset.mem_erase.mpr ⟨?_, bitSet_subset_tail hm hi⟩
  rintro rfl
  exact one_index_not_mem hν hi

theorem warmPrefix_subset {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hν : ν ∉ ones b m) : warmPrefixSet b m ν ⊆ warmIndexSet b m ν :=
  (Finset.filter_subset _ _).trans (bitSet_subset_warm hm hν)

theorem correctedDenominator_pos (b m : ℕ) (ν : Fin (b+1)) : 0 < correctedDenominator b m ν :=
  HalfProduct.warmDenominator_pos _ _ _ (halfWidth_pos _)

theorem correctedDenominator_le_height {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hνC : ν ∈ corralIndices b m) (hνB : ν ∉ ones b m) :
    correctedDenominator b m ν ≤ acceptedHeight (prefixLength b m) (b+1) := by
  have hνq := (Finset.mem_filter.mp hνC).2
  have hνT : ν.val+1 ∈ tailIndices (prefixLength b m) (b+1) :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt ν.isLt⟩
  have h := HalfProduct.warmDenominator_le_full (Q := halfPrefixSq (prefixLength b m))
    hνT (warmPrefix_subset hm hνB)
  change correctedDenominator b m ν ≤ 2*acceptedDenominatorBound (prefixLength b m) (b+1) at h
  have hD := halfPrefix_pos (prefixLength_bounds hm).1
  exact h.trans (Nat.mul_le_mul_right _ (show 2 ≤ b+1+2*halfPrefix (prefixLength b m) by omega))

theorem mixed_kappa_identity (D Q d a s t u : ℝ)
    (hd : d ≠ 0) (hH : 1+Q*(s+u) ≠ 0) (hJ : D-Q*(a+t) ≠ 0) (hK : 1+Q*s ≠ 0) :
    (1-splitCorrectionRatio D Q d a s t u)*((D-Q*(a+t))/(1+Q*(s+u))) =
      (D-Q*(a+d⁻¹))/(1+Q*s) := by
  unfold splitCorrectionRatio
  field_simp
  ring

theorem mixedKappa_prefix_formula {b m : ℕ} (hm : m < 2^b) (ν : Fin (b+1)) :
    mixedKappa b m (correctionRatio 3 b m ν) =
      (prefixWidth 3 (prefixLength b m)-prefixWidthSq 3 (prefixLength b m)*
        (reciprocalSum 3 (warmPrefixSet b m ν)+(widths 3 b ν)⁻¹)) /
          (1+prefixWidthSq 3 (prefixLength b m)*reciprocalSqSum 3 (warmPrefixSet b m ν)) := by
  let D := prefixWidth 3 (prefixLength b m)
  let Q := prefixWidthSq 3 (prefixLength b m)
  let a := reciprocalSum 3 (warmPrefixSet b m ν)
  let s := reciprocalSqSum 3 (warmPrefixSet b m ν)
  let t := reciprocalSum 3 ((bitSet b m).filter (ν.val+1 < ·))
  let u := reciprocalSqSum 3 ((bitSet b m).filter (ν.val+1 < ·))
  have hpart : reciprocalSum 3 (bitSet b m) = a+t := reciprocalSum_partition _ _ _
  have hparts : reciprocalSqSum 3 (bitSet b m) = s+u := reciprocalSqSum_partition _ _ _
  have hQ : 0 < Q := prefixWidthSq_pos (by norm_num) (by have := (prefixLength_bounds hm).1; omega)
  have hH : 0 < 1+Q*(s+u) := by rw [← hparts]; exact counter_denominator_pos _ _ _
  have hi : 0 < D/Q-(a+t) := by
    simpa only [insertionWeight, projectionScale, hpart] using insertionWeight_pos (c := 3) (by norm_num) hm
  have hJ : 0 < D-Q*(a+t) := by
    have h := (lt_div_iff₀ hQ).mp (sub_pos.mp hi)
    nlinarith
  have hK : 0 < 1+Q*s := counter_denominator_pos _ _ _
  unfold mixedKappa
  rw [correctionRatio_split (by norm_num) hm]
  unfold kappa
  rw [hpart, hparts]
  exact mixed_kappa_identity D Q (widths 3 b ν) a s t u
    (width_pos (by norm_num) _).ne' hH.ne' hJ.ne' hK.ne'

theorem mixedKappa_half_formula {b m : ℕ} (hm : m < 2^b) {ν : Fin (b+1)}
    (hνB : ν ∉ ones b m) : mixedKappa b m (correctionRatio 3 b m ν) =
      HalfProduct.warmKappa (warmIndexSet b m ν) (warmPrefixSet b m ν)
        (halfPrefix (prefixLength b m)) (halfPrefixSq (prefixLength b m)) (halfWidth (ν.val+1)) := by
  rw [mixedKappa_prefix_formula hm ν, prefixWidth_half_cast, prefixWidthSq_half_cast]
  simp only [widths, width_half_cast]
  exact HalfProduct.warmKappa_formula (warmPrefix_subset hm hνB) _ _ (halfWidth_pos _)

theorem mixedTail_formula (b m : ℕ) (θ : ℝ) (r : ℕ) :
    mixedTail b m θ r = reciprocalSum 3 ((bitSet b m).filter (r < ·))+
      mixedKappa b m θ*reciprocalSqSum 3 ((bitSet b m).filter (r < ·)) := by
  simp only [mixedTail, mixedMass, reciprocalSum, reciprocalSqSum,
    Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]

theorem mixedZero_formula (b m : ℕ) (θ : ℝ) (r : Fin (b+1)) :
    (1-θ)*zeroCoefficient 3 b m r+θ*projectedZero 3 b m r = mixedZero b m θ r := by
  rw [mixedZero, mixedTail_formula]
  unfold zeroCoefficient coefficientTail projectedZero mixedKappa
  ring

theorem corrected_zero_formula (b m : ℕ) (θ : ℝ)
    (j : {j : Fin (b+1) // j ∈ corralIndices b m}) (hj : j.val ∉ ones b m) :
    correctedWeights 3 b m θ (some (some j)) = mixedZero b m θ j.val := by
  simp only [correctedWeights, warmWeights, Option.elim_some, activeWeights,
    corralCoefficient, if_neg hj, projectedWeights, projectedCorralCoefficient]
  exact mixedZero_formula b m θ j.val

theorem corrected_one_formula (b m : ℕ) (θ : ℝ)
    (j : {j : Fin (b+1) // j ∈ corralIndices b m}) (hj : j.val ∈ ones b m) :
    correctedWeights 3 b m θ (some (some j)) = mixedMass b m θ (j.val.val+1)-
      ∑ r ∈ zeroBlock b m j.val, mixedZero b m θ r := by
  simp only [correctedWeights, warmWeights, Option.elim_some, activeWeights,
    corralCoefficient, if_pos hj, projectedWeights, projectedCorralCoefficient,
    oneCoefficient, projectedOne, ← mixedZero_formula]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold mixedMass mixedKappa widths
  simp only [div_eq_mul_inv]
  ring

end
end SPLP.Counter
