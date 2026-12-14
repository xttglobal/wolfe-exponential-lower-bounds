/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedMassDenominator
import SPLP.CounterResidual

namespace SPLP.Counter
open Encoding
noncomputable section

theorem activeWeights_abs_le_one {b m : ℕ} (hm : m < 2^b)
    (i : Option {j : Fin (b+1) // j ∈ corralIndices b m}) : |activeWeights 3 b m i| ≤ 1 := by
  have hp := activeWeights_pos (c := 3) (by norm_num) hm
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hp j).le) (Finset.mem_univ i)
  rw [activeWeights_sum 3 hm] at h
  rwa [abs_of_pos (hp i)]

theorem closedPoint_abs_le_one {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    |closedPoint 3 b m r| ≤ 1 := by
  have hc : (3 : ℝ) ≤ 3 := le_rfl
  have hd : 0 < widths 3 b r := width_pos (by norm_num) _
  have hk := kappa_bounds hc (prefixLength_bounds hm).1 (bitSet b m) (bitSet_after_prefix hm)
  by_cases hpre : r.val < prefixLength b m
  · have hpos := (closedPoint_signs hc hm).1 r hpre
    rw [abs_of_pos hpos, closedPoint_apply hm, if_pos hpre]
    have hL := (totalWeight_bounds hc (prefixLength_bounds hm).1 (bitSet b m)
      (bitSet_after_prefix hm)).1
    have := mul_nonneg hd.le hL
    linarith
  · by_cases hone : r ∈ ones b m
    · rw [closedPoint_apply hm, if_neg hpre, if_pos hone, abs_div, abs_neg,
        abs_of_pos hk.1, abs_of_pos hd]
      apply (div_le_one hd).mpr
      have hafter := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r,hone,rfl⟩)
      have hnext := prefixWidth_lt_next hc (prefixLength b m)
      have hmono := width_mono (by norm_num : (1 : ℝ) ≤ 3)
        (show prefixLength b m+1 ≤ r.val+1 by omega)
      exact hk.2.trans (hnext.le.trans hmono)
    · simp only [closedPoint_apply hm, if_neg hpre, if_neg hone, abs_zero, zero_le_one]

theorem accepted_norm_as_sum {b m : ℕ} (hm : m < 2^b) :
    ‖closedPoint 3 b m‖^2 = ∑ r : Fin (b+1), closedPoint 3 b m r := by
  have h := closedPoint_stationarity (c := 3) (by norm_num) hm
  simpa only [vertex, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.notMem_empty, if_false, sub_zero, mul_one] using h.symm

theorem accepted_norm_integer_scaled {b m : ℕ} (hm : m < 2^b) :
    IntegerScaled (acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (‖closedPoint 3 b m‖^2) := by
  rw [accepted_norm_as_sum hm]
  exact IntegerScaled.sum _ (fun r _ => closedPoint_integer_scaled hm r)

theorem accepted_norm_abs_le {b m : ℕ} (hm : m < 2^b) :
    |‖closedPoint 3 b m‖^2| ≤ (b+1 : ℕ) := by
  rw [accepted_norm_as_sum hm]
  simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
    abs_sum_le_card_mul Finset.univ (fun r _ => closedPoint_abs_le_one hm r)

theorem halfPrefix_pos {q : ℕ} (hq : 1 ≤ q) : 0 < halfPrefix q := by
  have h := prefixWidth_pos (c := 3) (by norm_num) (show 0 < q by omega)
  rw [prefixWidth_half_cast] at h
  have hR : (0 : ℝ) < halfPrefix q := by linarith
  exact_mod_cast hR

theorem accepted_kappa_abs_le {b m : ℕ} (hm : m < 2^b) :
    |kappa 3 (prefixLength b m) (bitSet b m)| ≤ (2*halfPrefix (prefixLength b m) : ℕ) := by
  have h := kappa_bounds (c := 3) (by norm_num) (prefixLength_bounds hm).1
    (bitSet b m) (bitSet_after_prefix hm)
  rw [abs_of_pos h.1]
  simpa only [prefixWidth_half_cast, Nat.cast_mul, Nat.cast_ofNat] using h.2

theorem accepted_oracle_inner_eq {b m : ℕ} (hm : m < 2^b) :
    inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m) =
      ‖closedPoint 3 b m‖^2 - kappa 3 (prefixLength b m) (bitSet b m) := by
  have h := closedPoint_improving_gap (c := 3) (by norm_num) hm
  linarith

theorem accepted_oracle_inner_scaled {b m : ℕ} (hm : m < 2^b) :
    IntegerScaled (acceptedDenominator (prefixLength b m) (b+1) (bitSet b m))
      (inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m)) := by
  rw [accepted_oracle_inner_eq hm]
  exact (accepted_norm_integer_scaled hm).sub (kappa_integer_scaled (bitSet_subset_tail hm))

theorem accepted_oracle_inner_abs_le {b m : ℕ} (hm : m < 2^b) :
    |inner ℝ (boxOracle 3 b (closedPoint 3 b m)) (closedPoint 3 b m)| ≤
      (b+1+2*halfPrefix (prefixLength b m) : ℕ) := by
  rw [accepted_oracle_inner_eq hm]
  have h := abs_sub (‖closedPoint 3 b m‖^2) (kappa 3 (prefixLength b m) (bitSet b m))
  have hn := accepted_norm_abs_le hm
  have hk := accepted_kappa_abs_le hm
  push_cast at *
  linarith

theorem accepted_column_inner_eq {b m : ℕ} (hm : m < 2^b) :
    inner ℝ (supportColumn 3 b (entering b m)) (closedPoint 3 b m) =
      kappa 3 (prefixLength b m) (bitSet b m) := by
  rw [supportColumn_inner]
  exact closedPoint_entering_mass (by norm_num) hm

end
end SPLP.Counter
