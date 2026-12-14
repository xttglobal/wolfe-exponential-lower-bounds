/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeScheduledTransfer

namespace SPLP.AffineNormTransfer
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pull back an arbitrary completed scheduled run. Image membership is
proved from the initial state and actual transitions, never assumed. -/
def pullbackScheduledRun (T : AffineNormTransfer E F) (L : F → E)
    (hL : Function.LeftInverse L T.map)
    {o : ℕ → E → E} {o' : ℕ → F → F}
    (ho : ∀ t x, o' t (T.map x) = T.map (o t x))
    {start : E} {N : ℕ} (run : WolfeScheduledRun o' (T.map start) N) :
    WolfeScheduledRun o start N where
  toWolfeScheduledPrefix := T.pullbackScheduledPrefix L hL ho run.toWolfeScheduledPrefix
  terminal := by
    change ‖L (run.point N)‖ ^ 2 ≤ inner ℝ (o N (L (run.point N))) (L (run.point N))
    have ht := run.terminal
    rw [← (T.scheduled_prefix_in_image L hL ho run.toWolfeScheduledPrefix N le_rfl).2,
      ho, T.norm_sq, T.inner_eq] at ht
    exact (mul_le_mul_iff_right₀ T.scale_pos).mp (by linarith)

end
end SPLP.AffineNormTransfer
