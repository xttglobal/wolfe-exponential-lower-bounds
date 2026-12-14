/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorFeasibility

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- A uniform bound on all actual subset projections is sufficient for
the entire correction transfer. The explicit input supplies this bound by
Cramer's rule; no trajectory bound is postulated here. -/
theorem correction_forward {p : κ → E} {b : E} {R L : ℝ}
    (hL : 0 ≤ L) (hR : R = 2 * (1 + Fintype.card κ * L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath (LeastSquaresProjectionOn p b) A w B u path)
    (hw : ∀ i ∈ A, |w i| ≤ L) :
    CorrectionPath (AffineProjectionOn (vertices p b R)) (support A) (weights R A w)
      (support B) (weights R B u) (path.map support) := by
  have hRpos : 0 < R := by rw [hR]; positivity
  have hmass (A : Finset κ) (z : κ → ℝ) (hz : ∀ i ∈ A, |z i| ≤ L) :
      0 < weights R A z none :=
    (by norm_num : (0 : ℝ) < 1/2).trans (anchor_half hL _ hR A (Finset.card_le_univ _) z hz)
  induction run with
  | @accept A w z hz hp =>
    apply CorrectionPath.accept (projection_forward hRpos.ne' hz)
    intro i hi
    cases i with
    | none => exact hmass A z (hproj A z hz)
    | some i => exact div_pos (hp i ((some_mem A i).mp hi)) hRpos
  | @delete A w z θ D B u path hz hbad hθ hD next ih =>
    have hzb := hproj A z hz
    have hwb := hmass A w hw
    have hzp := hmass A z hzb
    have hmix := mix_abs_bound A w z L hw hzb ⟨hθ.1,hθ.2.1⟩
    have hstep := (maximal_step_iff hRpos A w z hwb hzp θ).mpr hθ
    have hdel : AllowedDeletion (support A)
        (mixWeights (weights R A w) (weights R A z) θ) (oldImage D) := by
      rw [mix_identity]
      exact (allowedDeletion_image_iff R hRpos.ne' A D _
        (mixed_anchor_pos R A w z hwb hzp ⟨hθ.1,hθ.2.1⟩)).mpr hD
    have hn := ih (fun i hi => hmix i (Finset.sdiff_subset hi))
    rw [weights_sdiff R hD, ← mix_identity] at hn
    have hn' : CorrectionPath (AffineProjectionOn (vertices p b R))
        (support A \ oldImage D) (mixWeights (weights R A w) (weights R A z) θ)
        (support B) (weights R B u) (path.map support) := by
      rwa [support_sdiff]
    apply CorrectionPath.delete (projection_forward hRpos.ne' hz) _ hstep hdel hn'
    obtain ⟨i,hi,hzi⟩ := hbad
    exact ⟨some i, (some_mem A i).mpr hi, div_nonpos_of_nonpos_of_nonneg hzi hRpos.le⟩

/-- Pull back an arbitrary legal Wolfe correction, not a selected
simulation. Its anchor cannot be deleted; both allowed zero-deletion
conventions pull back, with identical minor-support lists. -/
theorem correction_pullback {p : κ → E} {b : E} {R L : ℝ}
    (hL : 0 ≤ L) (hR : R = 2 * (1 + Fintype.card κ * L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i| ≤ L)
    {X Y : Finset (Option κ)} {W U : Option κ → ℝ} {path : List (Finset (Option κ))}
    (run : CorrectionPath (AffineProjectionOn (vertices p b R)) X W Y U path)
    (A : Finset κ) (w : κ → ℝ) (hX : X = support A)
    (hW : ∀ i ∈ X, W i = weights R A w i) (hw : ∀ i ∈ A, |w i| ≤ L) :
    ∃ B u oldPath, Y = support B ∧ U = weights R B u ∧ path = oldPath.map support ∧
      CorrectionPath (LeastSquaresProjectionOn p b) A w B u oldPath := by
  have hRpos : 0 < R := by rw [hR]; positivity
  have hmass (A : Finset κ) (z : κ → ℝ) (hz : ∀ i ∈ A, |z i| ≤ L) :
      0 < weights R A z none :=
    (by norm_num : (0 : ℝ) < 1/2).trans (anchor_half hL _ hR A (Finset.card_le_univ _) z hz)
  induction run generalizing A w with
  | @accept X W Z hZ hp =>
    subst X
    let z : κ → ℝ := fun i => R * Z (some i)
    have hz : LeastSquaresProjectionOn p b A z := projection_pullback hRpos.ne' hZ
    have he : weights R A z = Z := weights_recover R A Z hRpos.ne' hZ.1
    refine ⟨A,z,[A],rfl,he.symm,rfl,CorrectionPath.accept hz ?_⟩
    intro i hi
    exact mul_pos hRpos (hp (some i) ((some_mem A i).mpr hi))
  | @delete X W Z θ D Y U path hZ hbad hθ hD next ih =>
    subst X
    let z : κ → ℝ := fun i => R * Z (some i)
    have hz : LeastSquaresProjectionOn p b A z := projection_pullback hRpos.ne' hZ
    have he : weights R A z = Z := weights_recover R A Z hRpos.ne' hZ.1
    have hzb := hproj A z hz
    have hwp := hmass A w hw
    have hzp := hmass A z hzb
    have hθ' : MaximalFeasibleStep (support A) (weights R A w) (weights R A z) θ :=
      hθ.congr (fun i hi => (hW i hi).symm) (fun i _ => congrFun he i)
    have hstep := (maximal_step_iff hRpos A w z hwp hzp θ).mp hθ'
    have hmixeq : ∀ i ∈ support A,
        weights R A (mixWeights w z θ) i = mixWeights W Z θ i := by
      intro i hi
      rw [← mix_identity]
      simp only [mixWeights, ← hW i hi, he]
    have hdel := hD.congr hmixeq
    obtain ⟨d,hd,hdelold⟩ := allowedDeletion_old R hRpos.ne' A (mixWeights w z θ)
      (mixed_anchor_pos R A w z hwp hzp ⟨hθ.1,hθ.2.1⟩) hdel
    have hnextX : support A \ D = support (A \ d) := by rw [hd, support_sdiff]
    have hnextW : ∀ i ∈ support A \ D,
        mixWeights W Z θ i = weights R (A \ d) (mixWeights w z θ) i := by
      rw [weights_sdiff R hdelold]
      intro i hi
      exact (hmixeq i (Finset.sdiff_subset hi)).symm
    have hmix := mix_abs_bound A w z L hw hzb ⟨hθ.1,hθ.2.1⟩
    obtain ⟨B,u,oldPath,hB,hu,hpath,hold⟩ := ih (A \ d) (mixWeights w z θ)
      hnextX hnextW (fun i hi => hmix i (Finset.sdiff_subset hi))
    refine ⟨B,u,A::oldPath,hB,hu,by simp only [List.map_cons,hpath],?_⟩
    apply CorrectionPath.delete hz _ hstep hdelold hold
    obtain ⟨i,hi,hzi⟩ := hbad
    rw [← he] at hzi
    cases i with
    | none => exact False.elim ((not_le.mpr hzp) hzi)
    | some i =>
      refine ⟨i,(some_mem A i).mp hi,?_⟩
      have hh := mul_nonpos_of_nonneg_of_nonpos hRpos.le hzi
      simpa only [weights, mul_div_cancel₀ _ hRpos.ne'] using hh

end
end SPLP.Anchor
