/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterWarmDenominators

namespace SPLP.Counter
open Encoding
noncomputable section

def correctedPoint (b m : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin (b+1)) :=
  (1-θ) • closedPoint 3 b m + θ • projectedPoint 3 b m

theorem projectedPoint_abs_le_one {b m : ℕ} (hm : m < 2^b) (r : Fin (b+1)) :
    |projectedPoint 3 b m r| ≤ 1 := by
  let q := prefixLength b m
  have hq : 1 ≤ q := (prefixLength_bounds hm).1
  have hpred : q-1+1 = q := by omega
  have hD : 0 < prefixWidth 3 q := prefixWidth_pos (by norm_num) (by omega)
  have hQ : 0 < prefixWidthSq 3 q := prefixWidthSq_pos (by norm_num) (by omega)
  have hd : 0 < width 3 q := width_pos (by norm_num) _
  have hstep : prefixWidth 3 q = prefixWidth 3 (q-1)+width 3 q := by
    unfold prefixWidth
    simpa only [hpred] using Finset.sum_range_succ (fun i => width 3 (i+1)) (q-1)
  have hD2 : prefixWidth 3 q < 2*width 3 q := by
    have h := prefixWidth_lt_next (c := 3) (by norm_num) (q-1)
    rw [hpred] at h
    linarith
  have hdQ : (width 3 q)^2 ≤ prefixWidthSq 3 q := by
    unfold prefixWidthSq
    have h := Finset.single_le_sum (s := Finset.range q)
      (f := fun i => (width 3 (i+1))^2) (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (show q-1 < q by omega))
    simpa only [hpred] using h
  change |if r.val < q then 1-widths 3 b r*projectionScale 3 b m else 0| ≤ 1
  split_ifs with hr
  · have hrpos : 0 < widths 3 b r := width_pos (by norm_num) _
    have hrle : widths 3 b r ≤ width 3 q := width_mono (by norm_num) (by omega)
    have hprod : widths 3 b r*prefixWidth 3 q ≤ 2*prefixWidthSq 3 q := by
      have h1 := mul_le_mul_of_nonneg_right hrle hD.le
      have h2 := mul_lt_mul_of_pos_left hD2 hd
      nlinarith
    have hlow : 0 ≤ widths 3 b r*projectionScale 3 b m :=
      mul_nonneg hrpos.le (div_pos hD hQ).le
    have hupp : widths 3 b r*projectionScale 3 b m ≤ 2 := by
      change widths 3 b r*(prefixWidth 3 q/prefixWidthSq 3 q) ≤ 2
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hQ).mpr hprod
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · norm_num

theorem correctedPoint_abs_le_one {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (r : Fin (b+1)) : |correctedPoint b m (correctionRatio 3 b m ν.val) r| ≤ 1 := by
  have hθ := correctionRatio_bounds (c := 3) (by norm_num) hm ν.property hνB
  have ha := closedPoint_abs_le_one hm r
  have hb := projectedPoint_abs_le_one hm r
  rw [correctedPoint, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ |(1-correctionRatio 3 b m ν.val)*closedPoint 3 b m r|+
        |correctionRatio 3 b m ν.val*projectedPoint 3 b m r| := abs_add_le _ _
    _ ≤ (1-correctionRatio 3 b m ν.val)*1+correctionRatio 3 b m ν.val*1 := by
      rw [abs_mul, abs_mul, abs_of_pos hθ.1, abs_of_pos (sub_pos.mpr hθ.2)]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left hb hθ.1.le)
    _ = 1 := by ring

theorem vertex_integer_coordinate {b : ℕ} (S : Finset (Fin (b+1))) (r : Fin (b+1)) :
    ∃ z : ℤ, (z : ℝ) = vertex (widths 3 b) S r := by
  by_cases hr : r ∈ S
  · refine ⟨1-(widthNat (r.val+1) : ℤ), ?_⟩
    change ((1-(widthNat (r.val+1) : ℤ) : ℤ) : ℝ) = 1-if r ∈ S then widths 3 b r else 0
    simp only [hr, if_true, Int.cast_sub, Int.cast_one,
      Int.cast_natCast, widthNat_cast, widths]
  · exact ⟨1, by simp [vertex, hr]⟩

theorem enlarged_integer_coordinate (b m : ℕ)
    (i : Option (Option {j : Fin (b+1) // j ∈ corralIndices b m})) (r : Fin (b+1)) :
    ∃ z : ℤ, (z : ℝ) = enlargedVertices 3 b m i r := by
  rcases i with _ | (_ | j)
  all_goals exact vertex_integer_coordinate _ r

theorem correctedPoint_integer_scaled {b m : ℕ} (hm : m < 2^b)
    (ν : {j : Fin (b+1) // j ∈ corralIndices b m}) (hνB : ν.val ∉ ones b m)
    (r : Fin (b+1)) :
    IntegerScaled (correctedDenominator b m ν.val)
      (correctedPoint b m (correctionRatio 3 b m ν.val) r) := by
  have hsum := IntegerScaled.sum Finset.univ (x := fun i =>
      correctedWeights 3 b m (correctionRatio 3 b m ν.val) i*enlargedVertices 3 b m i r) (by
    intro i _
    obtain ⟨z,hz⟩ := enlarged_integer_coordinate b m i r
    rw [← hz, mul_comm]
    exact (correctedWeights_integer_scaled hm ν hνB i).mul_int z)
  have heq := congrArg (fun x : EuclideanSpace ℝ (Fin (b+1)) => x r)
    (correctedWeights_combination (c := 3) (by norm_num) hm (correctionRatio 3 b m ν.val))
  change (∑ i, correctedWeights 3 b m (correctionRatio 3 b m ν.val) i •
    enlargedVertices 3 b m i) r = correctedPoint b m (correctionRatio 3 b m ν.val) r at heq
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at heq
  rwa [heq] at hsum

end
end SPLP.Counter
