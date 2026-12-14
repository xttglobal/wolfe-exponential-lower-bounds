/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PairExtension

namespace SPLP.PairExtension
noncomputable section
variable {κ : Type} [DecidableEq κ]

def oldImage (D : Finset κ) : Finset (Option (Option κ)) := D.image fun i => some (some i)

omit [DecidableEq κ] in
theorem old_injective : Function.Injective (fun i : κ => some (some i)) := by
  intro i j h
  simpa using h

theorem support_sdiff (A D : Finset κ) : support A\oldImage D=support (A\D) := by
  ext i
  rcases i with _ | (_ | i) <;> simp [support,oldImage]

theorem zero_filter (A : Finset κ) (w : κ → ℝ) {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1) :
    (support A).filter (fun i => weights ρ w i=0)=oldImage (A.filter (fun i => w i=0)) := by
  ext i
  rcases i with _ | (_ | i)
  · have hh := (weights_pair_pos w hρ.2).1.ne'
    simp [support,oldImage,hh]
  · have hh := (weights_pair_pos w hρ.2).2.ne'
    simp [support,oldImage,hh]
  · simp [support,oldImage,weights,mul_eq_zero,hρ.1.ne']

theorem allowedDeletion_image_iff (A D : Finset κ) (w : κ → ℝ) {ρ : ℝ}
    (hρ : ρ∈Set.Ioo 0 1) :
    AllowedDeletion (support A) (weights ρ w) (oldImage D) ↔ AllowedDeletion A w D := by
  simp only [AllowedDeletion,zero_filter A w hρ,oldImage,Finset.image_nonempty,
    Finset.image_subset_image_iff old_injective,Finset.card_image_of_injective _ old_injective,
    Finset.image_inj old_injective]

/-- A legal zero deletion in an extended support contains old labels only,
and is exactly a legal deletion in the normalized old support. -/
theorem allowedDeletion_old (A : Finset κ) (w : κ → ℝ) {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1)
    {D : Finset (Option (Option κ))} (hD : AllowedDeletion (support A) (weights ρ w) D) :
    ∃ d : Finset κ,D=oldImage d ∧ AllowedDeletion A w d := by
  have hd := hD.2.1
  rw [zero_filter A w hρ] at hd
  obtain ⟨d,_,he⟩ := Finset.subset_image_iff.mp hd
  refine ⟨d,he.symm,?_⟩
  apply (allowedDeletion_image_iff A d w hρ).mp
  simpa only [oldImage,he] using hD

theorem mixed_allowedDeletion (A D : Finset κ) (w z : κ → ℝ) {ρ σ θ : ℝ}
    (hρ : ρ∈Set.Ioo 0 1) (hσ : σ∈Set.Ioo 0 1) (hθ : θ∈Set.Icc 0 1) :
    AllowedDeletion (support A)
      (mixWeights (weights ρ w) (weights σ z) (Projective.step ρ σ θ)) (oldImage D) ↔
      AllowedDeletion A (mixWeights w z θ) D := by
  rw [mix_identity w z hρ.1 hσ.1 hθ]
  exact allowedDeletion_image_iff A D _ ⟨Projective.factor_pos hρ.1 hσ.1 hθ,factor_lt_one hρ hσ hθ⟩

theorem maximal_step_iff {A : Finset κ} {w z : κ → ℝ} {ρ σ θ : ℝ}
    (hρ : ρ∈Set.Ioo 0 1) (hσ : σ∈Set.Ioo 0 1) (hθ : θ∈Set.Icc 0 1) :
    MaximalFeasibleStep (support A) (weights ρ w) (weights σ z) (Projective.step ρ σ θ) ↔
      MaximalFeasibleStep A w z θ := by
  refine ⟨?_,maximal_step hρ hσ⟩
  intro h
  refine ⟨hθ.1,hθ.2,(feasible_iff A w z hρ hσ hθ).mp h.2.2.1,?_⟩
  intro τ hτ0 hτ1 hf
  have hτ : τ∈Set.Icc 0 1 := ⟨hτ0,hτ1⟩
  have ht := Projective.step_mem hρ.1 hσ.1 hτ
  have hh := h.2.2.2 _ ht.1 ht.2 ((feasible_iff A w z hρ hσ hτ).mpr hf)
  exact (Projective.step_le_iff hρ.1 hσ.1 hτ hθ).mp hh

end
end SPLP.PairExtension
