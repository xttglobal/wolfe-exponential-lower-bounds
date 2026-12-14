/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LeastSquaresProjection
import SPLP.CorrectionPath

namespace SPLP.Lift
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]
open Projective

/-- Every affine correction path lifts to the same complete support path,
for every positive scaling of the initial warm vector. -/
theorem correction_path_lifts {p : κ → EuclideanSpace ℝ ι} {A B : Finset κ}
    {w u : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath (AffineProjectionOn p) A w B u path) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ σ : ℝ, 0 < σ ∧
      CorrectionPath (LeastSquaresProjectionOn (column ∘ p) target) A (weights ρ w) B (weights σ u) path := by
  induction h generalizing ρ with
  | @accept A w z hz hp =>
    refine ⟨scale (weightedPoint p A z), scale_pos _, .accept (projection_lifts_on p hz) ?_⟩
    intro i hi
    exact mul_pos (scale_pos _) (hp i hi)
  | @delete A w z θ D B u path hz hbad hθ hD hnext ih =>
    let σ := scale (weightedPoint p A z)
    have hσ : 0 < σ := scale_pos _
    have hθmem : θ ∈ Set.Icc 0 1 := ⟨hθ.1, hθ.2.1⟩
    obtain ⟨τ, hτ, htail⟩ := ih (factor_pos hρ hσ hθmem)
    refine ⟨τ, hτ, .delete (projection_lifts_on p hz) ?_ (maximal_step hρ hσ hθ)
      ((allowedDeletion_iff A D w z hρ hσ hθmem).mpr hD) ?_⟩
    · obtain ⟨i, hi, hzi⟩ := hbad
      exact ⟨i, hi, mul_nonpos_of_nonneg_of_nonpos hσ.le hzi⟩
    · change CorrectionPath _ (A \ D) (mixWeights (weights ρ w) (weights σ z) (step ρ σ θ)) B (weights τ u) path
      rw [mix_identity w z hρ hσ hθmem]
      exact htail

/-- Converse transfer includes arbitrary least-squares projection choices,
zero/full steps and either allowed deletion rule. Normalization is derived
from the least-squares minimum, not assumed as an extra invariant. -/
theorem correction_path_normalizes {p : κ → EuclideanSpace ℝ ι} {A B : Finset κ}
    {W U : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath (LeastSquaresProjectionOn (column ∘ p) target) A W B U path)
    (w : κ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hW : W = weights ρ w) (hsum : ∑ i ∈ A, w i = 1) :
    ∃ u : κ → ℝ, ∃ σ : ℝ, 0 < σ ∧ CorrectionPath (AffineProjectionOn p) A w B u path ∧ U = weights σ u := by
  induction h generalizing w ρ with
  | @accept A W z hz hpos =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum]; norm_num)
    obtain ⟨hσ, hproj⟩ := projection_normalizes_on p hA hz
    refine ⟨fun i => z i / (∑ j ∈ A, z j), ∑ j ∈ A, z j, hσ, .accept hproj ?_, ?_⟩
    · intro i hi
      exact div_pos (hpos i hi) hσ
    · funext i
      exact (mul_div_cancel₀ (z i) hσ.ne').symm
  | @delete A W z β D B U path hz hbad hβ hD hnext ih =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum]; norm_num)
    obtain ⟨hσ, hproj⟩ := projection_normalizes_on p hA hz
    let σ := ∑ j ∈ A, z j
    let z' : κ → ℝ := fun i => z i / σ
    have hz' : z = weights σ z' := by
      funext i
      exact (mul_div_cancel₀ (z i) hσ.ne').symm
    let θ := step σ ρ β
    have hθmem : θ ∈ Set.Icc 0 1 := step_mem hσ hρ ⟨hβ.1, hβ.2.1⟩
    have hβeq : step ρ σ θ = β := step_inverse hσ hρ ⟨hβ.1, hβ.2.1⟩
    have hθ : MaximalFeasibleStep A w z' θ := by
      apply (maximal_step_iff hρ hσ hθmem).mp
      change MaximalFeasibleStep A (weights ρ w) (weights σ z') (step ρ σ θ)
      rw [hβeq, ← hW, ← hz']
      exact hβ
    have hD' : AllowedDeletion A (mixWeights w z' θ) D := by
      apply (allowedDeletion_iff A D w z' hρ hσ hθmem).mp
      change AllowedDeletion A (mixWeights (weights ρ w) (weights σ z') (step ρ σ θ)) D
      rw [hβeq, ← hW, ← hz']
      exact hD
    have hbad' : ∃ i ∈ A, z' i ≤ 0 := by
      obtain ⟨i, hi, hzi⟩ := hbad
      exact ⟨i, hi, div_nonpos_of_nonpos_of_nonneg hzi hσ.le⟩
    have hmixed : mixWeights W z β = weights (factor ρ σ θ) (mixWeights w z' θ) := by
      rw [hW, hz', ← hβeq]
      exact mix_identity w z' hρ hσ hθmem
    have hsum' : (∑ i ∈ A \ D, mixWeights w z' θ i) = 1 := by
      rw [hD'.sum_sdiff, mixWeights_sum, hsum, hproj.1]
      ring
    obtain ⟨u, τ, hτ, hpath, hU⟩ := ih (mixWeights w z' θ) (factor_pos hρ hσ hθmem) hmixed hsum'
    exact ⟨u, τ, hτ, .delete hproj hbad' hθ hD' hpath, hU⟩

/-- Equality of the complete possible support-path sets under lifting.
No independence or genericity assumption is needed for this correspondence. -/
theorem correction_support_paths_iff (p : κ → EuclideanSpace ℝ ι) (A B : Finset κ)
    (w : κ → ℝ) (path : List (Finset κ)) (hsum : ∑ i ∈ A, w i = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ u, CorrectionPath (AffineProjectionOn p) A w B u path) ↔
      ∃ U, CorrectionPath (LeastSquaresProjectionOn (column ∘ p) target) A (weights ρ w) B U path := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨σ, _, hh⟩ := correction_path_lifts h hρ
    exact ⟨weights σ u, hh⟩
  · rintro ⟨U, h⟩
    obtain ⟨u, _, _, hh, _⟩ := correction_path_normalizes h w hρ rfl hsum
    exact ⟨u, hh⟩

end
end SPLP.Lift
