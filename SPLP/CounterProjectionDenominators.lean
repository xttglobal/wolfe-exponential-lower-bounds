/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.IntegerScaled
import SPLP.CounterProjection

namespace SPLP.Counter
open Encoding
noncomputable section

def widthNat (i : ℕ) : ℕ := 1+3^i
def prefixSquareNat (q : ℕ) : ℕ := ∑ i ∈ Finset.range q, (widthNat (i+1))^2
def widthProduct (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, widthNat (i+1)
def projectionDenominator (b m : ℕ) : ℕ := prefixSquareNat (prefixLength b m)*widthProduct (b+1)

theorem widthNat_cast (i : ℕ) : (widthNat i : ℝ) = width 3 i := by
  simp [widthNat, width]

theorem prefixSquareNat_cast (q : ℕ) : (prefixSquareNat q : ℝ) = prefixWidthSq 3 q := by
  simp [prefixSquareNat, prefixWidthSq, widthNat_cast]

theorem widthProduct_pos (k : ℕ) : 0 < widthProduct k :=
  Finset.prod_pos (fun _ _ => by unfold widthNat; positivity)

theorem widthNat_dvd_product {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    widthNat i ∣ widthProduct k := by
  have h := Finset.dvd_prod_of_mem (fun j => widthNat (j+1))
    (show i-1 ∈ Finset.range k by simp; omega)
  simp only [Nat.sub_add_cancel hi] at h
  obtain ⟨e,he⟩ := h
  exact ⟨e,he⟩

theorem prefixSquareNat_pos {q : ℕ} (hq : 1 ≤ q) : 0 < prefixSquareNat q := by
  have h : (0 : ℝ) < prefixSquareNat q := by
    rw [prefixSquareNat_cast]
    exact prefixWidthSq_pos (by norm_num) (by omega)
  exact_mod_cast h

theorem prefixSquareNat_mono {q k : ℕ} (hq : q ≤ k) : prefixSquareNat q ≤ prefixSquareNat k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hq)

theorem projectionScale_scaled (b m : ℕ) :
    IntegerScaled (prefixSquareNat (prefixLength b m)) (projectionScale 3 b m) := by
  by_cases hq : prefixLength b m = 0
  · simp [projectionScale, hq, prefixSquareNat, prefixWidth, prefixWidthSq, IntegerScaled]
  · refine ⟨∑ i ∈ Finset.range (prefixLength b m), (widthNat (i+1) : ℤ), ?_⟩
    have hQ := prefixSquareNat_pos (show 1 ≤ prefixLength b m by omega)
    have hQR : prefixWidthSq 3 (prefixLength b m) ≠ 0 := by
      rw [← prefixSquareNat_cast]; positivity
    simp only [Int.cast_sum, Int.cast_natCast, widthNat_cast, prefixSquareNat_cast,
      projectionScale, prefixWidth]
    field_simp

theorem reciprocalSum_scaled {b m : ℕ} (B : Finset ℕ)
    (hB : ∀ i ∈ B, 1 ≤ i ∧ i ≤ b+1) :
    IntegerScaled (projectionDenominator b m) (reciprocalSum 3 B) := by
  apply IntegerScaled.sum
  intro i hi
  rw [← widthNat_cast]
  exact (IntegerScaled.inv_of_dvd (by unfold widthNat; positivity)
    (widthNat_dvd_product (hB i hi).1 (hB i hi).2)).enlarge _

theorem widths_inv_scaled (b m : ℕ) (r : Fin (b+1)) :
    IntegerScaled (projectionDenominator b m) ((widths 3 b r)⁻¹) := by
  change IntegerScaled _ ((width 3 (r.val+1))⁻¹)
  rw [← widthNat_cast]
  exact (IntegerScaled.inv_of_dvd (by unfold widthNat; positivity)
    (widthNat_dvd_product (by omega) (Nat.succ_le_of_lt r.isLt))).enlarge _

theorem projectionScale_scaled_full (b m : ℕ) :
    IntegerScaled (projectionDenominator b m) (projectionScale 3 b m) := by
  simpa only [projectionDenominator, Nat.mul_comm] using
    (projectionScale_scaled b m).enlarge (widthProduct (b+1))

theorem bitSet_index_bounds {b m : ℕ} {i : ℕ} (hi : i ∈ bitSet b m) :
    1 ≤ i ∧ i ≤ b+1 := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨by omega, Nat.succ_le_of_lt r.isLt⟩

theorem projectedZero_scaled (b m : ℕ) (r : Fin (b+1)) :
    IntegerScaled (projectionDenominator b m) (projectedZero 3 b m r) := by
  apply ((widths_inv_scaled b m r).sub ?_).sub ?_
  · exact (projectionScale_scaled_full b m).sub
      (reciprocalSum_scaled _ (fun _ hi => bitSet_index_bounds hi))
  · exact reciprocalSum_scaled _ (fun _ hi => bitSet_index_bounds (Finset.mem_filter.mp hi).1)

theorem projectedOne_scaled (b m : ℕ) (r : Fin (b+1)) :
    IntegerScaled (projectionDenominator b m) (projectedOne 3 b m r) :=
  (widths_inv_scaled b m r).sub (IntegerScaled.sum _ (fun j _ => projectedZero_scaled b m j))

theorem projectedWeights_scaled (b m : ℕ)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) :
    IntegerScaled (projectionDenominator b m) (projectedWeights 3 b m i) := by
  rcases i with _ | (_ | j)
  · exact (projectionScale_scaled_full b m).sub
      (reciprocalSum_scaled _ (fun _ hi => bitSet_index_bounds hi))
  · exact (IntegerScaled.one _).sub (projectionScale_scaled_full b m)
  · change IntegerScaled _ (if j.val ∈ ones b m then _ else _)
    split_ifs
    · exact projectedOne_scaled b m j.val
    · exact projectedZero_scaled b m j.val

theorem projectedPoint_scaled (b m : ℕ) (r : Fin (b+1)) :
    IntegerScaled (prefixSquareNat (prefixLength b m)) (projectedPoint 3 b m r) := by
  change IntegerScaled _ (if r.val < prefixLength b m then _ else 0)
  split_ifs
  · have h := (projectionScale_scaled b m).mul_int (widthNat (r.val+1))
    simp only [Int.cast_natCast, widthNat_cast] at h
    exact (IntegerScaled.one _).sub h
  · exact IntegerScaled.zero _

end
end SPLP.Counter
