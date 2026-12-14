/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedHeights

namespace SPLP.Counter.HalfProduct
open Encoding
noncomputable section

def product (S : Finset ℕ) : ℕ := ∏ i ∈ S, halfWidth i
def cofactor (S : Finset ℕ) (i : ℕ) : ℕ := ∏ j ∈ S.erase i, halfWidth j
def first (S R : Finset ℕ) : ℕ := ∑ i ∈ R, cofactor S i
def second (S R : Finset ℕ) : ℕ := ∑ i ∈ R, (cofactor S i)^2
def denominator (S R : Finset ℕ) (Q : ℕ) : ℕ := (product S)^2+Q*second S R
def numerator (S R : Finset ℕ) (D Q : ℕ) : ℤ := (D : ℤ)*product S-(Q : ℤ)*first S R
def warmKappa (S R : Finset ℕ) (D Q e : ℕ) : ℝ :=
  2*(product S : ℝ)*((e : ℝ)*numerator S R D Q-(Q : ℝ)*product S) /
    ((e : ℝ)*denominator S R Q)
def warmDenominator (S R : Finset ℕ) (Q e : ℕ) : ℕ := 2*e*denominator S R Q

theorem product_pos (S : Finset ℕ) : 0 < product S :=
  Finset.prod_pos (fun i _ => halfWidth_pos i)

theorem product_factor {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    product S = halfWidth i*cofactor S i :=
  (Finset.mul_prod_erase S halfWidth hi).symm

theorem cofactor_dvd {S : Finset ℕ} {i j : ℕ} (hj : j ∈ S) (hne : j ≠ i) :
    halfWidth j ∣ cofactor S i := by
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem halfWidth (Finset.mem_erase.mpr ⟨hne,hj⟩)
  exact ⟨a,ha⟩

theorem denominator_pos (S R : Finset ℕ) (Q : ℕ) : 0 < denominator S R Q := by
  have := product_pos S
  unfold denominator
  positivity

theorem warmDenominator_pos (S R : Finset ℕ) (Q : ℕ) {e : ℕ} (he : 0 < e) :
    0 < warmDenominator S R Q e := by
  exact Nat.mul_pos (Nat.mul_pos (by decide) he) (denominator_pos S R Q)

theorem reciprocal_first {S R : Finset ℕ} (hR : R ⊆ S) :
    reciprocalSum 3 R = (first S R : ℝ)/(2*product S) := by
  have hp : (product S : ℝ) ≠ 0 := by exact_mod_cast (product_pos S).ne'
  simp only [reciprocalSum, first, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hP := congrArg (fun n : ℕ => (n : ℝ)) (product_factor (hR hi))
  simp only [Nat.cast_mul] at hP
  have he : (halfWidth i : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos i).ne'
  rw [width_half_cast]
  field_simp
  nlinarith only [hP]

theorem reciprocal_second {S R : Finset ℕ} (hR : R ⊆ S) :
    reciprocalSqSum 3 R = (second S R : ℝ)/(4*(product S : ℝ)^2) := by
  have hp : (product S : ℝ) ≠ 0 := by exact_mod_cast (product_pos S).ne'
  simp only [reciprocalSqSum, second, Nat.cast_sum, Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hP := congrArg (fun n : ℕ => (n : ℝ)) (product_factor (hR hi))
  simp only [Nat.cast_mul] at hP
  have he : (halfWidth i : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos i).ne'
  rw [width_half_cast]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x^2) hP]

theorem warmKappa_formula {S R : Finset ℕ} (hR : R ⊆ S) (D Q : ℕ) {e : ℕ} (he : 0 < e) :
    (2*(D : ℝ)-4*(Q : ℝ)*(reciprocalSum 3 R+(2*(e : ℝ))⁻¹)) /
      (1+4*(Q : ℝ)*reciprocalSqSum 3 R) = warmKappa S R D Q e := by
  have hp : (product S : ℝ) ≠ 0 := by exact_mod_cast (product_pos S).ne'
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hK : (product S : ℝ)^2+(Q : ℝ)*second S R ≠ 0 := by
    have h := denominator_pos S R Q
    unfold denominator at h
    exact_mod_cast h.ne'
  rw [reciprocal_first hR, reciprocal_second hR]
  unfold warmKappa numerator denominator
  push_cast
  field_simp
  ring

theorem inactive_dvd {S R : Finset ℕ} {r Q : ℕ} (hr : r ∈ S) (hrR : r ∉ R) :
    halfWidth r ∣ denominator S R Q := by
  have hP : halfWidth r ∣ product S := ⟨cofactor S r, product_factor hr⟩
  unfold denominator
  apply dvd_add
  · simpa only [pow_two] using dvd_mul_of_dvd_left hP (product S)
  · apply dvd_mul_of_dvd_right
    unfold second
    apply Finset.dvd_sum
    intro i hi
    have hne : r ≠ i := by rintro rfl; exact hrR hi
    simpa only [pow_two] using dvd_mul_of_dvd_left (cofactor_dvd hr hne) (cofactor S i)

/-- This divisibility holds for every r in S, selected or absent. -/
theorem mass_numerator_dvd {S R : Finset ℕ} {r D Q : ℕ} (hr : r ∈ S) :
    (halfWidth r : ℤ) ∣ (denominator S R Q : ℤ)+(cofactor S r : ℤ)*numerator S R D Q := by
  have hP : (halfWidth r : ℤ) ∣ (product S : ℤ) :=
    ⟨cofactor S r, by exact_mod_cast product_factor hr⟩
  have hT : (halfWidth r : ℤ) ∣ (second S R : ℤ)-(cofactor S r : ℤ)*(first S R : ℤ) := by
    simp only [second, first, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    by_cases hir : i = r
    · subst i; simp [pow_two]
    · obtain ⟨a,ha⟩ := cofactor_dvd hr (Ne.symm hir)
      have hd : (halfWidth r : ℤ) ∣ (cofactor S i : ℤ) := ⟨a, by exact_mod_cast ha⟩
      apply dvd_sub
      · simpa only [pow_two] using dvd_mul_of_dvd_left hd (cofactor S i : ℤ)
      · exact dvd_mul_of_dvd_right hd _
  have heq : (denominator S R Q : ℤ)+(cofactor S r : ℤ)*numerator S R D Q =
      (product S : ℤ)^2+(D : ℤ)*product S*cofactor S r +
        (Q : ℤ)*((second S R : ℤ)-(cofactor S r : ℤ)*first S R) := by
    simp only [denominator, numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [heq]
  apply dvd_add
  · apply dvd_add
    · simpa only [pow_two] using dvd_mul_of_dvd_left hP (product S : ℤ)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP _) _
  · exact dvd_mul_of_dvd_right hT _

theorem warm_mass_scaled {S R : Finset ℕ} {r D Q e : ℕ} (hr : r ∈ S) (he : 0 < e) :
    IntegerScaled (warmDenominator S R Q e)
      ((width 3 r)⁻¹+warmKappa S R D Q e/(width 3 r)^2) := by
  have hPZ : (halfWidth r : ℤ) ∣ (product S : ℤ) :=
    ⟨cofactor S r, by exact_mod_cast product_factor hr⟩
  have hdiv : (halfWidth r : ℤ) ∣ (e : ℤ)*((denominator S R Q : ℤ)+
      (cofactor S r : ℤ)*numerator S R D Q)-(Q : ℤ)*product S*cofactor S r :=
    dvd_sub (dvd_mul_of_dvd_right (mass_numerator_dvd hr) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPZ _) _)
  obtain ⟨a,ha⟩ := hdiv
  have hK : (denominator S R Q : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos S R Q).ne'
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hrR : (halfWidth r : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos r).ne'
  have hP := congrArg (fun n : ℕ => (n : ℝ)) (product_factor hr)
  simp only [Nat.cast_mul] at hP
  have haR : (e : ℝ)*((denominator S R Q : ℝ)+(cofactor S r : ℝ)*numerator S R D Q)-
      (Q : ℝ)*product S*cofactor S r = (halfWidth r : ℝ)*a := by exact_mod_cast ha
  have hmass : (width 3 r)⁻¹+warmKappa S R D Q e/(width 3 r)^2 =
      ((e : ℝ)*((denominator S R Q : ℝ)+(cofactor S r : ℝ)*numerator S R D Q)-
        (Q : ℝ)*product S*cofactor S r) /
          (2*(e : ℝ)*halfWidth r*denominator S R Q) := by
    rw [warmKappa, width_half_cast]
    field_simp
    rw [hP]
    ring
  refine ⟨a, ?_⟩
  rw [hmass, haR]
  unfold warmDenominator
  push_cast
  field_simp

theorem inactive_inv_scaled {S R : Finset ℕ} {r Q e : ℕ} (hr : r ∈ S) (hrR : r ∉ R) :
    IntegerScaled (warmDenominator S R Q e) ((width 3 r)⁻¹) := by
  have hd : 2*halfWidth r ∣ 2*e*denominator S R Q := by
    obtain ⟨a,ha⟩ := inactive_dvd (Q := Q) hr hrR
    refine ⟨e*a, ?_⟩
    rw [ha]; ring
  have h := IntegerScaled.inv_of_dvd (Nat.mul_pos (by decide) (halfWidth_pos r)) hd
  change IntegerScaled (2*e*denominator S R Q) _
  simpa only [Nat.cast_mul, Nat.cast_ofNat, ← width_half_cast] using h

end
end SPLP.Counter.HalfProduct
