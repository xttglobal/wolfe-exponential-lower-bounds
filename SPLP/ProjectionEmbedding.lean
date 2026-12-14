/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionPathCongruence

namespace SPLP.Embedding
noncomputable section
variable {ι κ E : Type} [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend coefficients by zero outside an injectively relabeled family. -/
def weights (e : ι → κ) (w : ι → ℝ) : κ → ℝ := Function.extend e w 0

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem weights_apply (e : ι → κ) (he : Function.Injective e) (w : ι → ℝ) (i : ι) :
    weights e w (e i)=w i := he.extend_apply w 0 i

omit [DecidableEq ι] [DecidableEq κ] in
theorem weights_comp (e : ι → κ) (he : Function.Injective e) (w : ι → ℝ) :
    weights e w ∘ e=w := funext (weights_apply e he w)

omit [DecidableEq ι] in
theorem weightedPoint_image (p : κ → E) (e : ι → κ) (he : Function.Injective e)
    (A : Finset ι) (W : κ → ℝ) :
    weightedPoint p (A.image e) W=weightedPoint (p ∘ e) A (W ∘ e) := by
  exact Finset.sum_image (fun i _ j _ h => he h)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] in
theorem maintainedSet_image (p : κ → E) (e : ι → κ) (A : Finset ι) :
    maintainedSet p (A.image e)=maintainedSet (p ∘ e) A := by
  simp only [maintainedSet,Finset.coe_image,Set.image_image,Function.comp_def]

omit [DecidableEq ι] in
theorem affineProjection_image_iff (p : κ → E) (e : ι → κ) (he : Function.Injective e)
    (A : Finset ι) (W : κ → ℝ) :
    AffineProjectionOn p (A.image e) W ↔ AffineProjectionOn (p ∘ e) A (W ∘ e) := by
  simp only [AffineProjectionOn,weightedPoint_image p e he,maintainedSet_image]
  rw [Finset.sum_image (fun i _ j _ h => he h)]
  rfl

omit [DecidableEq ι] in
theorem leastSquaresProjection_image_iff (p : κ → E) (b : E) (e : ι → κ)
    (he : Function.Injective e) (A : Finset ι) (W : κ → ℝ) :
    LeastSquaresProjectionOn p b (A.image e) W ↔
      LeastSquaresProjectionOn (p ∘ e) b A (W ∘ e) := by
  constructor
  · intro h z
    have hh := h (weights e z)
    simpa only [weightedPoint_image p e he,weights_comp e he] using hh
  · intro h Z
    simpa only [weightedPoint_image p e he] using h (Z ∘ e)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] in
theorem maximal_step_image_iff (e : ι → κ) (A : Finset ι) (W Z : κ → ℝ) (θ : ℝ) :
    MaximalFeasibleStep (A.image e) W Z θ ↔
      MaximalFeasibleStep A (W ∘ e) (Z ∘ e) θ := by
  have hf (t : ℝ) : (∀ j∈A.image e,0≤mixWeights W Z t j) ↔
      ∀ i∈A,0≤mixWeights (W ∘ e) (Z ∘ e) t i := by
    constructor
    · intro h i hi
      exact h (e i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact h i hi
  simp only [MaximalFeasibleStep,hf]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] in
theorem allowedDeletion_image_iff (e : ι → κ) (he : Function.Injective e)
    (A D : Finset ι) (W : κ → ℝ) :
    AllowedDeletion (A.image e) W (D.image e) ↔ AllowedDeletion A (W ∘ e) D := by
  simp only [AllowedDeletion,Finset.filter_image,Finset.image_nonempty,
    Finset.image_subset_image_iff he,Finset.card_image_of_injective _ he,Finset.image_inj he,
    Function.comp_apply]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] [DecidableEq κ] in
theorem mix_weights (e : ι → κ) (he : Function.Injective e) (w z : ι → ℝ) (θ : ℝ) :
    mixWeights (weights e w) (weights e z) θ=weights e (mixWeights w z θ) := by
  classical
  funext j
  by_cases hj : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := hj
    simp only [mixWeights,weights_apply e he]
  · simp [weights,Function.extend_apply' _ _ j hj,mixWeights]

end
end SPLP.Embedding
