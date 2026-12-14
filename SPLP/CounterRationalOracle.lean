/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalProjectionCertificate
import SPLP.CounterPoint

namespace SPLP.RationalCertificate
noncomputable section

/-- The literal box oracle at c=2, with the manuscript's lower-endpoint
choice when a coordinate is zero, expressed over rational coordinates. -/
def counterOracle (b : ℕ) (y : Fin (b + 1) → ℚ) : Fin (b + 1) → ℚ :=
  fun j => if 0 ≤ y j then -(2 : ℚ) ^ (j.val + 1) else 1

theorem counterOracle_real (b : ℕ) (y : Fin (b + 1) → ℚ) :
    Counter.boxOracle 2 b (vector y) = vector (counterOracle b y) := by
  ext j
  change 1 - (if j ∈ Finset.univ.filter (fun r : Fin (b + 1) => 0 ≤ (y r : ℝ))
    then 1 + (2 : ℝ) ^ (j.val + 1) else 0) =
      ((if 0 ≤ y j then -(2 : ℚ) ^ (j.val + 1) else 1) : ℚ)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : 0 ≤ y j
  · have hjR : (0 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hj
    simp [hj, hjR]
  · have hjR : ¬ (0 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hj
    simp [hj, hjR]

end
end SPLP.RationalCertificate
