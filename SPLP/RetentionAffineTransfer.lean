/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeAffineTransfer
import SPLP.RetentionTrajectory

namespace SPLP
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Transport the complete history certificate, including strict improving
and terminal tests, through the verified affine metric identity. -/
def AffineNormTransfer.mapCertifiedTrajectory (T : AffineNormTransfer E F)
    {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {start : E} {N : ℕ} (ref : CertifiedTrajectory oracle start N) :
    CertifiedTrajectory oracle' (T.map start) N where
  point m := T.map (ref.point m)
  corral m := T.map '' ref.corral m
  history m := T.map '' ref.history m
  initial := congrArg T.map ref.initial
  history_initial := by rw [ref.history_initial, Set.image_singleton]
  history_step m hm := by rw [ref.history_step m hm, Set.image_insert_eq, horacle]
  corral_mem m hm := by
    rw [← T.map.image_convexHull]
    exact Set.mem_image_of_mem _ (ref.corral_mem m hm)
  history_optimal m hm := by
    rintro v ⟨x, hx, rfl⟩
    rw [T.norm_sq, T.inner_eq]
    linarith [mul_le_mul_of_nonneg_left (ref.history_optimal m hm x hx) T.scale_pos.le]
  improving m hm := by
    rw [horacle]
    exact (T.improving_iff _ _).mpr (ref.improving m hm)
  terminal := by
    rw [horacle, T.norm_sq, T.inner_eq]
    linarith [mul_le_mul_of_nonneg_left ref.terminal T.scale_pos.le]

/-- Permanent-memory agreement without assuming equality of histories or
assuming that the reference corral is already in the unknown run's history. -/
theorem permanentMemory_trajectory {oracle : E → E} {start : E} {N : ℕ}
    (ref : CertifiedTrajectory oracle start N) (hCH : ∀ m ≤ N, ref.corral m ⊆ ref.history m)
    (run : ExactRetentionRun oracle start N) (hfull : ∀ m ≤ N, run.retained m = run.history m) :
    ∀ m ≤ N, run.point m = ref.point m ∧ run.history m = ref.history m := by
  have hmin (m : ℕ) (hm : m ≤ N) := sandwiched_retention (hCH m hm)
    (Set.Subset.refl (ref.history m)) (ref.corral_mem m hm) (ref.history_optimal m hm)
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨run.initial.trans ref.initial.symm, run.history_initial.trans ref.history_initial.symm⟩
  | succ m ih =>
    intro hm
    have hm' : m < N := by omega
    obtain ⟨hp, hH⟩ := ih (by omega)
    have hnext : run.history (m + 1) = ref.history (m + 1) := by
      rw [run.history_step m hm', ref.history_step m hm', hp, hH]
    have hret := (hfull (m + 1) hm).trans hnext
    have hmem := run.point_mem m hm'
    have hc := run.correction m hm'
    rw [hret] at hmem hc
    exact ⟨(hmin (m + 1) hm).2.2 _ hmem (hc _ (hmin (m + 1) hm).1), hnext⟩

/-- A legal permanent-memory execution exists whenever a certified reference
corral is contained in the generated history. -/
def CertifiedTrajectory.permanentMemoryRun {oracle : E → E} {start : E} {N : ℕ}
    (ref : CertifiedTrajectory oracle start N) (hCH : ∀ m ≤ N, ref.corral m ⊆ ref.history m) :
    ExactRetentionRun oracle start N where
  point := ref.point
  retained := ref.history
  history := ref.history
  initial := ref.initial
  history_initial := ref.history_initial
  history_step := ref.history_step
  retained_history _ _ := Set.Subset.refl _
  point_mem m hm := (sandwiched_retention (hCH (m + 1) (by omega)) (Set.Subset.refl _)
    (ref.corral_mem (m + 1) (by omega)) (ref.history_optimal (m + 1) (by omega))).1
  correction m hm := (sandwiched_retention (hCH (m + 1) (by omega)) (Set.Subset.refl _)
    (ref.corral_mem (m + 1) (by omega)) (ref.history_optimal (m + 1) (by omega))).2.1

end
end SPLP
