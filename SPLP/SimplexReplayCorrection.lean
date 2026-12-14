/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayProjection
import SPLP.PairExtensionDeletion

namespace SPLP.Simplex
noncomputable section

/-- Every old affine correction path is reproduced with r and s on every
maintained support, under either legal zero-deletion convention. -/
theorem replay_correction_lifts (k : ℕ) {A B : Finset (Coord k)}
    {w u : Coord k → ℝ} {path : List (Finset (Coord k))}
    (run : CorrectionPath (AffineProjectionOn (vertices k)) A w B u path)
    {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1) :
    ∃ σ : ℝ,σ∈Set.Ioo 0 1 ∧ CorrectionPath (AffineProjectionOn (replayFamily k))
      (PairExtension.support A) (PairExtension.weights ρ w)
      (PairExtension.support B) (PairExtension.weights σ u) (path.map PairExtension.support) := by
  induction run generalizing ρ with
  | @accept A w z hz hp =>
    let σ := replayScale k (weightedPoint (vertices k) A z)
    have hσ := replayScale_bounds k (affine_weights_norm_pos k A z hz.1)
    exact ⟨σ,hσ,.accept (replay_projection k A z hz) ((PairExtension.positive_iff A z hσ).mpr hp)⟩
  | @delete A w z θ D B u path hz hbad hθ hD hnext ih =>
    let σ := replayScale k (weightedPoint (vertices k) A z)
    have hσ : σ∈Set.Ioo 0 1 := replayScale_bounds k (affine_weights_norm_pos k A z hz.1)
    have hθmem : θ∈Set.Icc 0 1 := ⟨hθ.1,hθ.2.1⟩
    have hf : Projective.factor ρ σ θ∈Set.Ioo 0 1 :=
      ⟨Projective.factor_pos hρ.1 hσ.1 hθmem,PairExtension.factor_lt_one hρ hσ hθmem⟩
    obtain ⟨τ,hτ,htail⟩ := ih hf
    refine ⟨τ,hτ,.delete (replay_projection k A z hz) ?_
      (PairExtension.maximal_step hρ hσ hθ)
      ((PairExtension.mixed_allowedDeletion A D w z hρ hσ hθmem).mpr hD) ?_⟩
    · obtain ⟨i,hi,hzi⟩ := hbad
      exact ⟨some (some i),(PairExtension.old_mem A i).mpr hi,
        mul_nonpos_of_nonneg_of_nonpos hσ.1.le hzi⟩
    · rw [PairExtension.support_sdiff,PairExtension.mix_identity w z hρ.1 hσ.1 hθmem]
      exact htail

/-- Conversely, every actual correction of the enlarged family normalizes
to an old correction with exactly the corresponding support list. This
includes arbitrary affine projection choices, full and zero steps, and
all orders of tied deletions. -/
theorem replay_correction_normalizes (k : ℕ)
    {C B : Finset (Option (Option (Coord k)))}
    {W U : Option (Option (Coord k)) → ℝ}
    {path : List (Finset (Option (Option (Coord k))))}
    (run : CorrectionPath (AffineProjectionOn (replayFamily k)) C W B U path)
    (A : Finset (Coord k)) (hC : C=PairExtension.support A) (w : Coord k → ℝ)
    {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1) (hW : W=PairExtension.weights ρ w)
    (hsum : ∑ i∈A,w i=1) :
    ∃ (b : Finset (Coord k)) (u : Coord k → ℝ) (σ : ℝ) (oldpath : List (Finset (Coord k))),
      σ∈Set.Ioo 0 1 ∧ CorrectionPath (AffineProjectionOn (vertices k)) A w b u oldpath ∧
      B=PairExtension.support b ∧ U=PairExtension.weights σ u ∧ path=oldpath.map PairExtension.support := by
  classical
  induction run generalizing A w ρ with
  | @accept C W Z hZ hp =>
    subst C
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum];norm_num)
    obtain ⟨σ,z,hσ,hz,he⟩ := replay_projection_normalizes k A hA Z hZ
    have hp' : ∀ i∈A,0<z i := (PairExtension.positive_iff A z hσ).mp (he ▸ hp)
    exact ⟨A,z,σ,[A],hσ,.accept hz hp',rfl,he,rfl⟩
  | @delete C W Z β D B U path hZ hbad hβ hD hnext ih =>
    subst C
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum];norm_num)
    obtain ⟨σ,z,hσ,hz,he⟩ := replay_projection_normalizes k A hA Z hZ
    let θ := Projective.step σ ρ β
    have hβmem : β∈Set.Icc 0 1 := ⟨hβ.1,hβ.2.1⟩
    have hθmem : θ∈Set.Icc 0 1 := Projective.step_mem hσ.1 hρ.1 hβmem
    have hβeq : Projective.step ρ σ θ=β := Projective.step_inverse hσ.1 hρ.1 hβmem
    have hθ : MaximalFeasibleStep A w z θ := by
      apply (PairExtension.maximal_step_iff hρ hσ hθmem).mp
      rw [hβeq,← hW,← he]
      exact hβ
    have hmixed : mixWeights W Z β=PairExtension.weights (Projective.factor ρ σ θ) (mixWeights w z θ) := by
      rw [hW,he,← hβeq]
      exact PairExtension.mix_identity w z hρ.1 hσ.1 hθmem
    have hf : Projective.factor ρ σ θ∈Set.Ioo 0 1 :=
      ⟨Projective.factor_pos hρ.1 hσ.1 hθmem,PairExtension.factor_lt_one hρ hσ hθmem⟩
    have hDmixed := hD
    rw [hmixed] at hDmixed
    obtain ⟨d,hd,hdel⟩ := PairExtension.allowedDeletion_old A (mixWeights w z θ) hf hDmixed
    have hbad' : ∃ i∈A,z i≤0 := by
      by_contra! hp
      have hp' := (PairExtension.positive_iff A z hσ).mpr hp
      obtain ⟨i,hi,hzi⟩ := hbad
      rw [he] at hzi
      exact (not_lt_of_ge hzi) (hp' i hi)
    have hC' : PairExtension.support A\D=PairExtension.support (A\d) := by
      rw [hd,PairExtension.support_sdiff]
    have hs' : ∑ i∈A\d,mixWeights w z θ i=1 := by
      rw [hdel.sum_sdiff,mixWeights_sum,hsum,hz.1]
      ring
    obtain ⟨b,u,τ,oldpath,hτ,hpath,hB,hU,hpaths⟩ :=
      ih (A\d) hC' (mixWeights w z θ) hf hmixed hs'
    refine ⟨b,u,τ,A::oldpath,hτ,.delete hz hbad' hθ hdel hpath,hB,hU,?_⟩
    simp only [List.map_cons,hpaths]

end
end SPLP.Simplex
