/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeAffineTransfer
import SPLP.CorrectionPath

namespace SPLP.AffineNormTransfer
noncomputable section
variable {E F κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (T : AffineNormTransfer E F)

/-- The full support path transports with the same projected coefficients,
step parameters, and deletion witnesses at every recursive constructor. -/
theorem correctionPath_iff [DecidableEq κ] (p : κ → E) (A B : Finset κ)
    (w u : κ → ℝ) (path : List (Finset κ)) :
    CorrectionPath (AffineProjectionOn (T.map ∘ p)) A w B u path ↔
      CorrectionPath (AffineProjectionOn p) A w B u path := by
  constructor
  · intro h
    induction h with
    | accept hp hpos => exact .accept ((T.projection_iff _ _ _).mp hp) hpos
    | delete hp hbad hstep hdel _ ih =>
      exact .delete ((T.projection_iff _ _ _).mp hp) hbad hstep hdel ih
  · intro h
    induction h with
    | accept hp hpos => exact .accept ((T.projection_iff _ _ _).mpr hp) hpos
    | delete hp hbad hstep hdel _ ih =>
      exact .delete ((T.projection_iff _ _ _).mpr hp) hbad hstep hdel ih

variable (L : F → E) (hL : Function.LeftInverse L T.map)
include hL

theorem left_image (C : Set E) : L '' (T.map '' C) = C := by
  rw [Set.image_image]
  change (L ∘ T.map) '' C = C
  have he : L ∘ T.map = id := funext hL
  rw [he, Set.image_id]

/-- Every executed state stays in the image; no image condition on the
arbitrary target run is assumed. -/
theorem run_in_image {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {start : E} {N : ℕ} (run : WolfeRun oracle' (T.map start) N) :
    ∀ m ≤ N, T.map '' (L '' run.corral m) = run.corral m ∧
      T.map (L (run.point m)) = run.point m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [run.initial_corral, Set.image_singleton, run.initial, hL start, and_self]
  | succ m ih =>
    intro hm
    obtain ⟨hC, hy⟩ := ih (by omega)
    have hs := run.step m (by omega)
    rw [← hC, ← hy] at hs
    obtain ⟨D, z, _, hD, hz⟩ := T.majorCycle_pullback horacle hs
    rw [hD, hz, T.left_image L hL, hL]
    exact ⟨rfl, rfl⟩

/-- Pull back an arbitrary completed run, preserving every executed point,
corral and minor count. The duration remains a free parameter. -/
def pullbackRun {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {start : E} {N : ℕ} (run : WolfeRun oracle' (T.map start) N) :
    WolfeRun oracle start N where
  point m := L (run.point m)
  corral m := L '' run.corral m
  minorCount := run.minorCount
  initial := by rw [run.initial, hL]
  initial_corral := by rw [run.initial_corral, Set.image_singleton, hL]
  step m hm := by
    obtain ⟨hC, hy⟩ := T.run_in_image L hL horacle run m hm.le
    have hs := run.step m hm
    rw [← hC, ← hy] at hs
    obtain ⟨D, z, hs, hD, hz⟩ := T.majorCycle_pullback horacle hs
    simpa only [hD, hz, T.left_image L hL, hL z] using hs
  terminal := by
    have ht := run.terminal
    rw [← (T.run_in_image L hL horacle run N le_rfl).2, horacle,
      T.norm_sq, T.inner_eq] at ht
    exact (mul_le_mul_iff_right₀ T.scale_pos).mp (by linarith)

end
end SPLP.AffineNormTransfer
