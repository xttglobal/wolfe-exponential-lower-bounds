/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeOracleSchedule
import SPLP.WolfePullback

namespace SPLP.AffineNormTransfer
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (T : AffineNormTransfer E F) (L : F → E) (hL : Function.LeftInverse L T.map)

include hL in
theorem scheduled_prefix_in_image {o : ℕ → E → E} {o' : ℕ → F → F}
    (ho : ∀ t x, o' t (T.map x) = T.map (o t x))
    {start : E} {N : ℕ} (run : WolfeScheduledPrefix o' (T.map start) N) :
    ∀ t ≤ N, T.map '' (L '' run.corral t) = run.corral t ∧ T.map (L (run.point t)) = run.point t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [run.initial_corral, Set.image_singleton, run.initial, hL start, and_self]
  | succ t ih =>
    intro ht
    obtain ⟨hC, hy⟩ := ih (by omega)
    have hs := run.step t (by omega)
    rw [← hC, ← hy] at hs
    obtain ⟨D, z, _, hD, hz⟩ := T.majorCycle_pullback (ho t) hs
    rw [hD, hz, T.left_image L hL, hL]
    exact ⟨rfl, rfl⟩

def pullbackScheduledPrefix {o : ℕ → E → E} {o' : ℕ → F → F}
    (ho : ∀ t x, o' t (T.map x) = T.map (o t x))
    {start : E} {N : ℕ} (run : WolfeScheduledPrefix o' (T.map start) N) :
    WolfeScheduledPrefix o start N where
  point t := L (run.point t)
  corral t := L '' run.corral t
  minorCount := run.minorCount
  initial := by rw [run.initial, hL]
  initial_corral := by rw [run.initial_corral, Set.image_singleton, hL]
  step t ht := by
    obtain ⟨hC, hy⟩ := T.scheduled_prefix_in_image L hL ho run t ht.le
    have hs := run.step t ht
    rw [← hC, ← hy] at hs
    obtain ⟨D, z, hs, hD, hz⟩ := T.majorCycle_pullback (ho t) hs
    simpa only [hD, hz, T.left_image L hL, hL z] using hs

def mapScheduledPrefix {o : ℕ → E → E} {o' : ℕ → F → F}
    (ho : ∀ t x, o' t (T.map x) = T.map (o t x))
    {start : E} {N : ℕ} (run : WolfeScheduledPrefix o start N) :
    WolfeScheduledPrefix o' (T.map start) N where
  point t := T.map (run.point t)
  corral t := T.map '' run.corral t
  minorCount := run.minorCount
  initial := by rw [run.initial]
  initial_corral := by rw [run.initial_corral, Set.image_singleton]
  step t ht := T.majorCycle_map (ho t) (run.step t ht)

def mapScheduledRun {o : ℕ → E → E} {o' : ℕ → F → F}
    (ho : ∀ t x, o' t (T.map x) = T.map (o t x))
    {start : E} {N : ℕ} (run : WolfeScheduledRun o start N) :
    WolfeScheduledRun o' (T.map start) N where
  toWolfeScheduledPrefix := T.mapScheduledPrefix ho run.toWolfeScheduledPrefix
  terminal := by
    change ‖T.map (run.point N)‖ ^ 2 ≤ inner ℝ (o' N (T.map (run.point N))) (T.map (run.point N))
    rw [ho, T.norm_sq, T.inner_eq]
    have hh := mul_le_mul_of_nonneg_left run.terminal T.scale_pos.le
    linarith only [hh]

end
end SPLP.AffineNormTransfer
