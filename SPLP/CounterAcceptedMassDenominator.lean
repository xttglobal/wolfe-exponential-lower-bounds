/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedScalars

namespace SPLP.Counter
open Encoding
noncomputable section

theorem acceptedDenominator_inactive_dvd {q k r : ℕ} {B : Finset ℕ}
    (hr : r ∈ tailIndices q k) (hrB : r ∉ B) :
    halfWidth r ∣ acceptedDenominator q k B := by
  have hP : halfWidth r ∣ tailProduct q k := ⟨tailCofactor q k r, tailProduct_factor hr⟩
  unfold acceptedDenominator
  apply dvd_add
  · simpa only [pow_two] using dvd_mul_of_dvd_left hP (tailProduct q k)
  · apply dvd_mul_of_dvd_right
    unfold scaledSecond
    apply Finset.dvd_sum
    intro i hi
    have hne : r ≠ i := by rintro rfl; exact hrB hi
    simpa only [pow_two] using dvd_mul_of_dvd_left (tailCofactor_dvd hr hne) (tailCofactor q k i)

/-- Selected-bit cancellation. Products may share factors; no coprimality
hypothesis is needed. -/
theorem accepted_mass_numerator_dvd {q k r : ℕ} {B : Finset ℕ}
    (hr : r ∈ tailIndices q k) (hrB : r ∈ B) :
    (halfWidth r : ℤ) ∣ (acceptedDenominator q k B : ℤ) +
      (tailCofactor q k r : ℤ)*acceptedNumerator q k B := by
  have hP : (halfWidth r : ℤ) ∣ (tailProduct q k : ℤ) :=
    ⟨tailCofactor q k r, by exact_mod_cast tailProduct_factor hr⟩
  have hS : (halfWidth r : ℤ) ∣ (scaledSecond q k B : ℤ) -
      (tailCofactor q k r : ℤ)*(scaledFirst q k B : ℤ) := by
    simp only [scaledSecond, scaledFirst, Nat.cast_sum, Nat.cast_pow,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    by_cases hir : i = r
    · subst i
      simp [pow_two]
    · obtain ⟨a,ha⟩ := tailCofactor_dvd hr (Ne.symm hir)
      have hd : (halfWidth r : ℤ) ∣ (tailCofactor q k i : ℤ) := ⟨a, by exact_mod_cast ha⟩
      apply dvd_sub
      · simpa only [pow_two] using dvd_mul_of_dvd_left hd (tailCofactor q k i : ℤ)
      · exact dvd_mul_of_dvd_right hd _
  have heq : (acceptedDenominator q k B : ℤ) +
      (tailCofactor q k r : ℤ)*acceptedNumerator q k B =
      (tailProduct q k : ℤ)^2 + (halfPrefix q : ℤ)*tailProduct q k*tailCofactor q k r +
      (halfPrefixSq q : ℤ)*((scaledSecond q k B : ℤ) -
        (tailCofactor q k r : ℤ)*scaledFirst q k B) := by
    simp only [acceptedDenominator, acceptedNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [heq]
  apply dvd_add
  · apply dvd_add
    · simpa only [pow_two] using dvd_mul_of_dvd_left hP (tailProduct q k : ℤ)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP _) _
  · exact dvd_mul_of_dvd_right hS _

theorem accepted_mass_integer_scaled {q k r : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) (hrB : r ∈ B) :
    IntegerScaled (2*acceptedDenominator q k B)
      ((width 3 r)⁻¹ + kappa 3 q B / (width 3 r)^2) := by
  obtain ⟨a,ha⟩ := accepted_mass_numerator_dvd (hB hrB) hrB
  have hK : (acceptedDenominator q k B : ℝ) ≠ 0 := by
    exact_mod_cast (acceptedDenominator_pos q k B).ne'
  have he : (halfWidth r : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos r).ne'
  have hP := congrArg (fun n : ℕ => (n : ℝ)) (tailProduct_factor (hB hrB))
  simp only [Nat.cast_mul] at hP
  have haR : (acceptedDenominator q k B : ℝ) +
      (tailCofactor q k r : ℝ)*acceptedNumerator q k B = (halfWidth r : ℝ)*a := by
    exact_mod_cast ha
  have hmass : (width 3 r)⁻¹ + kappa 3 q B/(width 3 r)^2 =
      ((acceptedDenominator q k B : ℝ) + (tailCofactor q k r : ℝ)*acceptedNumerator q k B) /
        (2*(halfWidth r : ℝ)*acceptedDenominator q k B) := by
    rw [kappa_half_formula hB, width_half_cast]
    field_simp
    rw [hP]
    ring
  refine ⟨a, ?_⟩
  rw [hmass, haR]
  push_cast
  field_simp

theorem coefficientTail_integer_scaled {b m : ℕ} (hm : m < 2^b) (r : ℕ) :
    IntegerScaled (2*acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (coefficientTail 3 b m r) := by
  have h := IntegerScaled.sum ((bitSet b m).filter (r < ·)) (fun i hi =>
    accepted_mass_integer_scaled (bitSet_subset_tail hm) (Finset.mem_filter.mp hi).1)
  simpa only [coefficientTail, reciprocalSum, reciprocalSqSum, Finset.sum_add_distrib,
    Finset.mul_sum, div_eq_mul_inv] using h

theorem zeroCoefficient_integer_scaled {b m : ℕ} (hm : m < 2^b) {r : Fin (b+1)}
    (hr : r ∈ corralIndices b m) (hrB : r ∉ ones b m) :
    IntegerScaled (2*acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (zeroCoefficient 3 b m r) := by
  have hrq := (Finset.mem_filter.mp hr).2
  have hrt : r.val+1 ∈ tailIndices (prefixLength b m) (b+1) :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt r.isLt⟩
  have hnot : r.val+1 ∉ bitSet b m := by
    rintro hi
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
    have hji : j = r := Fin.ext (by omega)
    exact hrB (hji ▸ hj)
  have hd := Nat.mul_dvd_mul_left 2 (acceptedDenominator_inactive_dvd hrt hnot)
  have hinv := IntegerScaled.inv_of_dvd (Nat.mul_pos (by decide) (halfWidth_pos _)) hd
  have hinv' : IntegerScaled (2*acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      ((widths 3 b r)⁻¹) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ← width_half_cast, widths] using hinv
  exact hinv'.sub (coefficientTail_integer_scaled hm (r.val+1))

theorem oneCoefficient_integer_scaled {b m : ℕ} (hm : m < 2^b) {j : Fin (b+1)}
    (hj : j ∈ ones b m) :
    IntegerScaled (2*acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (oneCoefficient 3 b m j) := by
  have hmass := accepted_mass_integer_scaled (bitSet_subset_tail hm)
    (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hsum := IntegerScaled.sum (zeroBlock b m j) (fun r hr =>
    zeroCoefficient_integer_scaled hm (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2.1).2.2)
  simpa only [oneCoefficient, widths, div_eq_mul_inv] using hmass.sub hsum

theorem activeWeights_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (i : Option {j : Fin (b+1) // j ∈ corralIndices b m}) :
    IntegerScaled (2*acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (activeWeights 3 b m i) := by
  rcases i with _ | j
  · exact (IntegerScaled.one _).sub (totalWeight_integer_scaled (bitSet_subset_tail hm))
  · change IntegerScaled _ (if j.val ∈ ones b m then _ else _)
    split_ifs with hj
    · exact oneCoefficient_integer_scaled hm hj
    · exact zeroCoefficient_integer_scaled hm j.property hj

end
end SPLP.Counter
