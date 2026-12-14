/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterProjectionDenominators

namespace SPLP.Counter
open Encoding
noncomputable section

def halfWidth (i : ℕ) : ℕ := (1+3^i)/2
def halfPrefix (q : ℕ) : ℕ := ∑ i ∈ Finset.range q, halfWidth (i+1)
def halfPrefixSq (q : ℕ) : ℕ := ∑ i ∈ Finset.range q, (halfWidth (i+1))^2
def tailIndices (q k : ℕ) : Finset ℕ := Finset.Icc (q+1) k
def tailProduct (q k : ℕ) : ℕ := ∏ i ∈ tailIndices q k, halfWidth i
def tailCofactor (q k i : ℕ) : ℕ := ∏ j ∈ (tailIndices q k).erase i, halfWidth j
def scaledFirst (q k : ℕ) (B : Finset ℕ) : ℕ := ∑ i ∈ B, tailCofactor q k i
def scaledSecond (q k : ℕ) (B : Finset ℕ) : ℕ := ∑ i ∈ B, (tailCofactor q k i)^2
def acceptedDenominator (q k : ℕ) (B : Finset ℕ) : ℕ :=
  (tailProduct q k)^2 + halfPrefixSq q * scaledSecond q k B
def acceptedNumerator (q k : ℕ) (B : Finset ℕ) : ℤ :=
  (halfPrefix q : ℤ)*tailProduct q k - (halfPrefixSq q : ℤ)*scaledFirst q k B

theorem twice_halfWidth (i : ℕ) : 2*halfWidth i = 1+3^i := by
  have h : (1+3^i)%2 = 0 := by norm_num [Nat.add_mod, Nat.pow_mod]
  unfold halfWidth
  omega

theorem halfWidth_pos (i : ℕ) : 0 < halfWidth i := by
  have h : 0 < 2*halfWidth i := by rw [twice_halfWidth]; positivity
  exact Nat.pos_of_mul_pos_left h

theorem width_half_cast (i : ℕ) : width 3 i = 2*(halfWidth i : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (twice_halfWidth i)
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem prefixWidth_half_cast (q : ℕ) : prefixWidth 3 q = 2*(halfPrefix q : ℝ) := by
  simp only [prefixWidth, halfPrefix, Nat.cast_sum, width_half_cast, Finset.mul_sum]

theorem prefixWidthSq_half_cast (q : ℕ) : prefixWidthSq 3 q = 4*(halfPrefixSq q : ℝ) := by
  simp only [prefixWidthSq, halfPrefixSq, Nat.cast_sum, Nat.cast_pow,
    width_half_cast, mul_pow, Finset.mul_sum]
  norm_num

theorem tailProduct_pos (q k : ℕ) : 0 < tailProduct q k :=
  Finset.prod_pos (fun i _ => halfWidth_pos i)

theorem tailProduct_factor {q k i : ℕ} (hi : i ∈ tailIndices q k) :
    tailProduct q k = halfWidth i * tailCofactor q k i := by
  exact (Finset.mul_prod_erase (tailIndices q k) halfWidth hi).symm

theorem tailCofactor_dvd {q k i j : ℕ} (hj : j ∈ tailIndices q k) (hne : j ≠ i) :
    halfWidth j ∣ tailCofactor q k i := by
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem halfWidth (Finset.mem_erase.mpr ⟨hne,hj⟩)
  exact ⟨a,ha⟩

theorem acceptedDenominator_pos (q k : ℕ) (B : Finset ℕ) :
    0 < acceptedDenominator q k B := by
  have := tailProduct_pos q k
  unfold acceptedDenominator
  positivity

theorem bitSet_subset_tail {b m : ℕ} (hm : m < 2^b) :
    bitSet b m ⊆ tailIndices (prefixLength b m) (b+1) := by
  intro i hi
  have hlo := bitSet_after_prefix hm i hi
  have hhi := (bitSet_index_bounds hi).2
  exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩

theorem reciprocalSum_half {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) :
    reciprocalSum 3 B = (scaledFirst q k B : ℝ)/(2*tailProduct q k) := by
  have hp : (tailProduct q k : ℝ) ≠ 0 := by exact_mod_cast (tailProduct_pos q k).ne'
  simp only [reciprocalSum, scaledFirst, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hiP := congrArg (fun n : ℕ => (n : ℝ)) (tailProduct_factor (hB hi))
  simp only [Nat.cast_mul] at hiP
  have he : (halfWidth i : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos i).ne'
  rw [width_half_cast]
  field_simp
  nlinarith only [hiP]

theorem reciprocalSqSum_half {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) :
    reciprocalSqSum 3 B = (scaledSecond q k B : ℝ)/(4*(tailProduct q k : ℝ)^2) := by
  have hp : (tailProduct q k : ℝ) ≠ 0 := by exact_mod_cast (tailProduct_pos q k).ne'
  simp only [reciprocalSqSum, scaledSecond, Nat.cast_sum, Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hiP := congrArg (fun n : ℕ => (n : ℝ)) (tailProduct_factor (hB hi))
  simp only [Nat.cast_mul] at hiP
  have he : (halfWidth i : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos i).ne'
  rw [width_half_cast]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x^2) hiP]

end
end SPLP.Counter
