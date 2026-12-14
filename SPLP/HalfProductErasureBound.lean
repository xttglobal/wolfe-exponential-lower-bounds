/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.HalfProductDenominator

namespace SPLP.Counter.HalfProduct
noncomputable section

theorem cofactor_erase_factor {S : Finset ℕ} {i ν : ℕ}
    (hν : ν ∈ S) (hi : i ∈ S.erase ν) :
    cofactor S i = halfWidth ν*cofactor (S.erase ν) i := by
  have hνi : ν ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hi).1,hν⟩
  have h := Finset.mul_prod_erase (S.erase i) halfWidth hνi
  rw [Finset.erase_right_comm (a := i) (b := ν)] at h
  exact h.symm

theorem denominator_erase_factor {S R : Finset ℕ} {ν Q : ℕ}
    (hν : ν ∈ S) (hR : R ⊆ S.erase ν) :
    denominator S R Q = (halfWidth ν)^2*denominator (S.erase ν) R Q := by
  have hT : second S R = (halfWidth ν)^2*second (S.erase ν) R := by
    simp only [second, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cofactor_erase_factor hν (hR hi), mul_pow]
  unfold denominator
  rw [product_factor hν, hT]
  change (halfWidth ν*product (S.erase ν))^2+Q*((halfWidth ν)^2*second (S.erase ν) R) = _
  ring

theorem denominator_mono {S R T : Finset ℕ} (hRT : R ⊆ T) (Q : ℕ) :
    denominator S R Q ≤ denominator S T Q := by
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hRT)

/-- The original accepted bound dominates every deleted-index warm bound. -/
theorem warmDenominator_le_full {S R : Finset ℕ} {ν Q : ℕ}
    (hν : ν ∈ S) (hR : R ⊆ S.erase ν) :
    warmDenominator (S.erase ν) R Q (halfWidth ν) ≤ 2*denominator S S Q := by
  have he : halfWidth ν ≤ (halfWidth ν)^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right (halfWidth ν) (halfWidth_pos ν)
  calc
    _ ≤ 2*(halfWidth ν)^2*denominator (S.erase ν) R Q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)
    _ = 2*denominator S R Q := by rw [denominator_erase_factor hν hR]; ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (denominator_mono (hR.trans (Finset.erase_subset _ _)) Q)

end
end SPLP.Counter.HalfProduct
