/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterHalfWidths

namespace SPLP.Counter
open Encoding
noncomputable section

theorem kappa_half_formula {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) :
    kappa 3 q B = 2*(tailProduct q k : ℝ)*acceptedNumerator q k B /
      acceptedDenominator q k B := by
  have hp : (tailProduct q k : ℝ) ≠ 0 := by exact_mod_cast (tailProduct_pos q k).ne'
  have hK : (tailProduct q k : ℝ)^2 + halfPrefixSq q*(scaledSecond q k B : ℝ) ≠ 0 := by
    have h := acceptedDenominator_pos q k B
    unfold acceptedDenominator at h
    exact_mod_cast h.ne'
  rw [kappa, prefixWidth_half_cast, prefixWidthSq_half_cast,
    reciprocalSum_half hB, reciprocalSqSum_half hB]
  unfold acceptedNumerator acceptedDenominator
  push_cast
  field_simp
  ring

theorem totalWeight_half_formula {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) :
    totalWeight 3 q B =
      ((scaledFirst q k B : ℝ)*tailProduct q k + halfPrefix q*(scaledSecond q k B : ℝ)) /
        (2*acceptedDenominator q k B) := by
  have hp : (tailProduct q k : ℝ) ≠ 0 := by exact_mod_cast (tailProduct_pos q k).ne'
  have hK : (tailProduct q k : ℝ)^2 + halfPrefixSq q*(scaledSecond q k B : ℝ) ≠ 0 := by
    have h := acceptedDenominator_pos q k B
    unfold acceptedDenominator at h
    exact_mod_cast h.ne'
  rw [totalWeight_formula, prefixWidth_half_cast, prefixWidthSq_half_cast,
    reciprocalSum_half hB, reciprocalSqSum_half hB]
  unfold acceptedDenominator
  push_cast
  field_simp
  ring

theorem kappa_integer_scaled {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) : IntegerScaled (acceptedDenominator q k B) (kappa 3 q B) := by
  have hK : (acceptedDenominator q k B : ℝ) ≠ 0 := by
    exact_mod_cast (acceptedDenominator_pos q k B).ne'
  refine ⟨2*(tailProduct q k : ℤ)*acceptedNumerator q k B, ?_⟩
  rw [kappa_half_formula hB]
  push_cast
  field_simp

theorem totalWeight_integer_scaled {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) :
    IntegerScaled (2*acceptedDenominator q k B) (totalWeight 3 q B) := by
  have hK : (acceptedDenominator q k B : ℝ) ≠ 0 := by
    exact_mod_cast (acceptedDenominator_pos q k B).ne'
  refine ⟨(scaledFirst q k B*tailProduct q k + halfPrefix q*scaledSecond q k B : ℕ), ?_⟩
  rw [totalWeight_half_formula hB]
  push_cast
  field_simp

theorem prefixCoordinate_integer_scaled {q k : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) (r : ℕ) :
    IntegerScaled (acceptedDenominator q k B) (1-width 3 r*totalWeight 3 q B) := by
  have hK : (acceptedDenominator q k B : ℝ) ≠ 0 := by
    exact_mod_cast (acceptedDenominator_pos q k B).ne'
  refine ⟨(acceptedDenominator q k B : ℤ) - (halfWidth r : ℤ)*
    (scaledFirst q k B*tailProduct q k + halfPrefix q*scaledSecond q k B : ℕ), ?_⟩
  rw [totalWeight_half_formula hB, width_half_cast]
  push_cast
  field_simp

theorem kappa_div_width_integer_scaled {q k r : ℕ} {B : Finset ℕ}
    (hB : B ⊆ tailIndices q k) (hr : r ∈ tailIndices q k) :
    IntegerScaled (acceptedDenominator q k B) (kappa 3 q B / width 3 r) := by
  have hK : (acceptedDenominator q k B : ℝ) ≠ 0 := by
    exact_mod_cast (acceptedDenominator_pos q k B).ne'
  have he : (halfWidth r : ℝ) ≠ 0 := by exact_mod_cast (halfWidth_pos r).ne'
  have hP := congrArg (fun n : ℕ => (n : ℝ)) (tailProduct_factor hr)
  simp only [Nat.cast_mul] at hP
  refine ⟨(tailCofactor q k r : ℤ)*acceptedNumerator q k B, ?_⟩
  rw [kappa_half_formula hB, width_half_cast]
  push_cast
  field_simp
  rw [hP]
  ring

theorem closedPoint_integer_scaled {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    IntegerScaled (acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (closedPoint 3 b m r) := by
  have hB := bitSet_subset_tail hm
  rw [closedPoint_apply hm]
  split_ifs with hpre hone
  · exact prefixCoordinate_integer_scaled hB (r.val+1)
  · have hr := hB (Finset.mem_image.mpr ⟨r,hone,rfl⟩)
    have h := kappa_div_width_integer_scaled hB hr
    simpa only [zero_sub, neg_div, widths] using (IntegerScaled.zero _).sub h
  · exact IntegerScaled.zero _

end
end SPLP.Counter
