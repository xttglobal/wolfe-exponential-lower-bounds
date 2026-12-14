/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LiftScaling

namespace SPLP.Lift
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Every weighted lifted least-squares projection represents the lift of the
actual reference affine minimum. This identifies physical iterates, not only
supports, and makes the following full-input gradient comparison applicable. -/
theorem weighted_projection_point (p : κ → EuclideanSpace ℝ ι) (a : κ → ℝ)
    (hs : ∑ i,a i=1) {y : EuclideanSpace ℝ ι} (ha : ∑ i,a i • p i=y)
    (hmin : ∀ v∈affineSpan ℝ (Set.range p),‖y‖≤‖v‖)
    (ω : κ → ℝ) (hω : ∀ i,0<ω i) (X : κ → ℝ)
    (hX : LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target Finset.univ X) :
    weightedPoint (Diagonal.columns ω (column ∘ p)) Finset.univ X=spanPoint y := by
  let u : κ → ℝ := fun i => ω i*X i
  have hpoint : weightedPoint (Diagonal.columns ω (column ∘ p)) Finset.univ X=
      ∑ i,u i • column (p i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Diagonal.columns,Function.comp_apply,smul_smul,u,mul_comm]
  have hu : ∀ z : κ → ℝ,‖(∑ i,u i • column (p i))-target‖≤‖(∑ i,z i • column (p i))-target‖ := by
    intro z
    have h := hX (Diagonal.weights ω z)
    rw [Diagonal.weightedPoint_eq ω hω,hpoint] at h
    exact h
  have h := affine_minimum_lifts p a hs ha hmin
  rw [hpoint]
  apply h.2.2 u
  have hh := hu (fun i => scale y*a i)
  rwa [h.1,spanPoint_sub_target] at hh

end
end SPLP.Lift

namespace SPLP.CorrectionPath
variable {κ : Type} [DecidableEq κ]

/-- Every completed correction ends at an actual projection on its output support. -/
theorem output_projection {P : Finset κ → (κ → ℝ) → Prop}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath P A w B u path) : P B u := by
  induction run with
  | accept hz _ => exact hz
  | delete _ _ _ _ _ ih => exact ih

end SPLP.CorrectionPath
