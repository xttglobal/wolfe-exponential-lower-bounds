/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioEncoding

namespace SPLP.Counter
noncomputable section

def splitCorrectionRatio (D Q d a b t u : ℝ) : ℝ :=
  Q * ((d⁻¹-t)*(1+Q*b) + (Q*d⁻¹-D+Q*a)*u) /
    ((D-Q*(a+t))*(1+Q*b))

theorem reciprocalSqSum_partition (c : ℝ) (B : Finset ℕ) (r : ℕ) :
    reciprocalSqSum c B = reciprocalSqSum c (B.filter (· ≤ r)) +
      reciprocalSqSum c (B.filter (r < ·)) := by
  simpa [reciprocalSqSum, not_le] using
    (Finset.sum_filter_add_sum_filter_not B (fun β => β ≤ r)
      (fun β => ((width c β)^2)⁻¹)).symm

/-- The small polynomial certificates describe the actual counter ratio.
All nonzero denominators follow from c >= 3 and a nonterminal counter state. -/
theorem correctionRatio_split {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm : m < 2^b) (r : Fin (b+1)) :
    correctionRatio c b m r =
      splitCorrectionRatio (prefixWidth c (prefixLength b m))
        (prefixWidthSq c (prefixLength b m)) (widths c b r)
        (reciprocalSum c ((bitSet b m).filter (· ≤ r.val+1)))
        (reciprocalSqSum c ((bitSet b m).filter (· ≤ r.val+1)))
        (reciprocalSum c ((bitSet b m).filter (r.val+1 < ·)))
        (reciprocalSqSum c ((bitSet b m).filter (r.val+1 < ·))) := by
  let D := prefixWidth c (prefixLength b m)
  let Q := prefixWidthSq c (prefixLength b m)
  let a := reciprocalSum c ((bitSet b m).filter (· ≤ r.val+1))
  let s := reciprocalSqSum c ((bitSet b m).filter (· ≤ r.val+1))
  let t := reciprocalSum c ((bitSet b m).filter (r.val+1 < ·))
  let u := reciprocalSqSum c ((bitSet b m).filter (r.val+1 < ·))
  have hq := (prefixLength_bounds hm).1
  have hQ : 0 < Q := prefixWidthSq_pos (by linarith) (by omega)
  have hpart : reciprocalSum c (bitSet b m) = a+t :=
    reciprocalSum_partition c (bitSet b m) (r.val+1)
  have hparts : reciprocalSqSum c (bitSet b m) = s+u :=
    reciprocalSqSum_partition c (bitSet b m) (r.val+1)
  have hH : 0 < 1+Q*(s+u) := by
    rw [← hparts]
    exact counter_denominator_pos c (prefixLength b m) (bitSet b m)
  have hi : 0 < D/Q-(a+t) := by
    simpa only [insertionWeight,projectionScale,hpart] using insertionWeight_pos hc hm
  have hJ : 0 < D-Q*(a+t) := by
    have hlt := (lt_div_iff₀ hQ).mp (sub_pos.mp hi)
    nlinarith
  have hK : 0 < 1+Q*s := by
    have hs : 0 ≤ s := reciprocalSqSum_nonneg c _
    positivity
  change correctionRatio c b m r = splitCorrectionRatio D Q (widths c b r) a s t u
  calc
    _ = (((widths c b r)⁻¹-t) - (D-Q*(a+t))/(1+Q*(s+u))*u) /
        (D/Q-(a+t) - (D-Q*(a+t))/(1+Q*(s+u))*u) := by
      unfold correctionRatio zeroCoefficient coefficientTail projectedZero insertionWeight projectionScale kappa
      rw [hpart,hparts]
      change ((widths c b r)⁻¹-(t+(D-Q*(a+t))/(1+Q*(s+u))*u)) /
        ((widths c b r)⁻¹-(t+(D-Q*(a+t))/(1+Q*(s+u))*u) -
          ((widths c b r)⁻¹-(D/Q-(a+t))-t)) = _
      congr 1 <;> ring
    _ = _ := ratio_split_identity D Q (widths c b r) a s t u hQ.ne' hH.ne' hJ.ne' hK.ne'

/-- Every genuine bad-coordinate ratio of Wolfe's minor step is covered. -/
theorem actual_correctionRatio_split {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm : m < 2^b) (j : {j : Fin (b+1) // j ∈ corralIndices b m})
    (hj : j.val ∉ ones b m) :
    warmWeights c b m (some (some j)) /
      (warmWeights c b m (some (some j)) - projectedWeights c b m (some (some j))) =
      splitCorrectionRatio (prefixWidth c (prefixLength b m))
        (prefixWidthSq c (prefixLength b m)) (widths c b j.val)
        (reciprocalSum c ((bitSet b m).filter (· ≤ j.val.val+1)))
        (reciprocalSqSum c ((bitSet b m).filter (· ≤ j.val.val+1)))
        (reciprocalSum c ((bitSet b m).filter (j.val.val+1 < ·)))
        (reciprocalSqSum c ((bitSet b m).filter (j.val.val+1 < ·))) := by
  rw [actual_correctionRatio c b m j hj]
  exact correctionRatio_split hc hm j.val

end
end SPLP.Counter
