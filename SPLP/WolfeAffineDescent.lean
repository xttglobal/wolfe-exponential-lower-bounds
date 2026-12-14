/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSDescent

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- Every actual affine correction weakly decreases the norm from any
normalized warm point, including zero-length intermediate ratio steps. -/
theorem MinorCorrection.affine_norm_le {p : κ → E} {A B : Finset κ} {w u : κ → ℝ} {n : ℕ}
    (run : MinorCorrection p A w B u n) (hs : ∑ i ∈ A, w i = 1) :
    ‖weightedPoint p B u‖ ≤ ‖weightedPoint p A w‖ := by
  induction run with
  | accept hz _ => exact hz.2 _ (weightedPoint_mem_affineSpan hs)
  | @delete A w z θ D B u n hz _ hθ hD next ih =>
    have hs' : ∑ i ∈ A \ D, mixWeights w z θ i = 1 := by
      rw [hD.sum_sdiff, mixWeights_sum, hs, hz.1]
      ring
    have hn := ih hs'
    rw [hD.weightedPoint_sdiff p] at hn
    have hm := residual_mix_norm_le p 0 A w z ⟨hθ.1, hθ.2.1⟩
    simp only [sub_zero] at hm
    have hp := mul_le_mul_of_nonneg_left (hz.2 _ (weightedPoint_mem_affineSpan hs)) hθ.1
    nlinarith only [hn, hm, hp]

end
end SPLP
