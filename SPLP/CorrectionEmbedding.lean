/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ProjectionEmbedding

namespace SPLP.Embedding
noncomputable section
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Injective relabeling transports every complete correction path into
the full input; labels outside the image are never made active. -/
theorem correction_path_image (e : ι → κ) (he : Function.Injective e)
    {P : Finset ι → (ι → ℝ) → Prop} {Q : Finset κ → (κ → ℝ) → Prop}
    (hproj : ∀ A W,Q (A.image e) W ↔ P A (W ∘ e))
    {A B : Finset ι} {w u : ι → ℝ} {path : List (Finset ι)}
    (run : CorrectionPath P A w B u path) :
    CorrectionPath Q (A.image e) (weights e w) (B.image e) (weights e u)
      (path.map (fun A => A.image e)) := by
  induction run with
  | @accept A w z hz hp =>
    have hZ : Q (A.image e) (weights e z) := (hproj A _).mpr (by simpa only [weights_comp e he] using hz)
    apply CorrectionPath.accept hZ
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa only [weights_apply e he] using hp i hi
  | @delete A w z θ D B u path hz hbad hθ hD hnext ih =>
    have hZ : Q (A.image e) (weights e z) := (hproj A _).mpr (by simpa only [weights_comp e he] using hz)
    have hθ' : MaximalFeasibleStep (A.image e) (weights e w) (weights e z) θ := by
      apply (maximal_step_image_iff e A _ _ θ).mpr
      simpa only [weights_comp e he] using hθ
    have hD' : AllowedDeletion (A.image e) (mixWeights (weights e w) (weights e z) θ) (D.image e) := by
      apply (allowedDeletion_image_iff e he A D _).mpr
      rw [mix_weights e he,weights_comp e he]
      exact hD
    refine .delete hZ ?_ hθ' hD' ?_
    · obtain ⟨i,hi,hzi⟩ := hbad
      exact ⟨e i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,by simpa only [weights_apply e he] using hzi⟩
    · rw [← Finset.image_sdiff A D he,mix_weights e he]
      exact ih

/-- Every correction whose initial support is in an embedded family stays
in that family and pulls back to precisely the corresponding old path.
This includes arbitrary projection coefficients outside active supports. -/
theorem correction_path_pullback (e : ι → κ) (he : Function.Injective e)
    {P : Finset ι → (ι → ℝ) → Prop} {Q : Finset κ → (κ → ℝ) → Prop}
    (hproj : ∀ A W,Q (A.image e) W ↔ P A (W ∘ e))
    {C B : Finset κ} {W U : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath Q C W B U path) (A : Finset ι) (hC : C=A.image e) :
    ∃ (b : Finset ι) (oldpath : List (Finset ι)),B=b.image e ∧
      path=oldpath.map (fun A => A.image e) ∧
      CorrectionPath P A (W ∘ e) b (U ∘ e) oldpath := by
  induction run generalizing A with
  | @accept C W Z hZ hp =>
    subst C
    exact ⟨A,[A],rfl,rfl,.accept ((hproj A Z).mp hZ)
      (fun i hi => hp (e i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩))⟩
  | @delete C W Z θ D B U path hZ hbad hθ hD hnext ih =>
    subst C
    have hDsub : D⊆A.image e := fun i hi => (Finset.mem_filter.mp (hD.2.1 hi)).1
    obtain ⟨d,_,hd⟩ := Finset.subset_image_iff.mp hDsub
    have hC' : A.image e\D=(A\d).image e := by rw [← hd,← Finset.image_sdiff A d he]
    obtain ⟨b,oldpath,hB,hpath,hcorr⟩ := ih (A\d) hC'
    refine ⟨b,A::oldpath,hB,by simp only [List.map_cons,hpath],?_⟩
    have hd' : AllowedDeletion A (mixWeights (W ∘ e) (Z ∘ e) θ) d := by
      apply (allowedDeletion_image_iff e he A d (mixWeights W Z θ)).mp
      rwa [hd]
    apply CorrectionPath.delete ((hproj A Z).mp hZ) _ ((maximal_step_image_iff e A W Z θ).mp hθ) hd' hcorr
    obtain ⟨j,hj,hzj⟩ := hbad
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi,hzj⟩

/-- Exact equality of all possible support-path sets under an injective
embedding, with the input coefficients extended by zero. -/
theorem correction_support_paths_image_iff (e : ι → κ) (he : Function.Injective e)
    {P : Finset ι → (ι → ℝ) → Prop} {Q : Finset κ → (κ → ℝ) → Prop}
    (hproj : ∀ A W,Q (A.image e) W ↔ P A (W ∘ e))
    (A B : Finset ι) (w : ι → ℝ) (path : List (Finset ι)) :
    (∃ u,CorrectionPath P A w B u path) ↔
      ∃ U,CorrectionPath Q (A.image e) (weights e w) (B.image e) U (path.map (fun A => A.image e)) := by
  constructor
  · rintro ⟨u,run⟩
    exact ⟨weights e u,correction_path_image e he hproj run⟩
  · rintro ⟨U,run⟩
    obtain ⟨b,oldpath,hB,hpath,hcorr⟩ := correction_path_pullback e he hproj run A rfl
    have hb : B=b := (Finset.image_inj he).mp hB
    have hi : Function.Injective (fun A : Finset ι => A.image e) := fun _ _ h => (Finset.image_inj he).mp h
    have hp : path=oldpath := (List.map_injective_iff.mpr hi) hpath
    subst b
    subst oldpath
    exact ⟨U ∘ e,by simpa only [weights_comp e he] using hcorr⟩

end
end SPLP.Embedding
