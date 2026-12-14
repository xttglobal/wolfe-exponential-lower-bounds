/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSExecution
import SPLP.WeightedLiftSupport

namespace SPLP
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

/-- The exact weighted lifted coefficients of a normalized affine state. -/
def canonicalNNLSWeights (p : κ → EuclideanSpace ℝ ι) (ω : κ → ℝ)
    (A : Finset κ) (a : κ → ℝ) : κ → ℝ :=
  Diagonal.weights ω (Projective.weights (Lift.scale (weightedPoint p A a)) a)

omit [DecidableEq κ] in
theorem canonicalNNLSWeights_point (p : κ → EuclideanSpace ℝ ι) (ω : κ → ℝ)
    (hω : ∀ i,0<ω i) (A : Finset κ) (a : κ → ℝ) (hs : ∑ i∈A,a i=1) :
    weightedPoint (Diagonal.columns ω (Lift.column ∘ p)) A (canonicalNNLSWeights p ω A a)=
      Lift.spanPoint (weightedPoint p A a) := by
  rw [canonicalNNLSWeights,Diagonal.weightedPoint_eq ω hω]
  exact Lift.weighted_lifted_point p hs

theorem canonicalNNLSWeights_projection (p : κ → EuclideanSpace ℝ ι) (ω : κ → ℝ)
    (hω : ∀ i,0<ω i) (A : Finset κ) (a : κ → ℝ) (ha : AffineProjectionOn p A a) :
    LeastSquaresProjectionOn (Diagonal.columns ω (Lift.column ∘ p)) Lift.target A
      (canonicalNNLSWeights p ω A a) := Diagonal.projection_scaled hω (Lift.projection_lifts_on p ha)

theorem canonicalNNLSWeights_coefficients [Fintype κ] (p : κ → EuclideanSpace ℝ ι)
    (hp : AffineIndependent ℝ p) (ω : κ → ℝ) (hω : ∀ i,0<ω i)
    (A : Finset κ) (a : κ → ℝ) (ha : AffineProjectionOn p A a) (W : κ → ℝ)
    (hW : LeastSquaresProjectionOn (Diagonal.columns ω (Lift.column ∘ p)) Lift.target A W) :
    ∀ i∈A,W i=canonicalNNLSWeights p ω A a i :=
  Lift.weighted_projection_coefficients_on p hp A a ha ω hω W hW

/-- The actual zero-insertion warm vector is precisely the canonical vector
of the zero-inserted affine coefficients; its normalization is unchanged. -/
theorem canonicalNNLSWeights_insert (p : κ → EuclideanSpace ℝ ι) (ω : κ → ℝ)
    (A : Finset κ) (a : κ → ℝ) (i : κ) (hi : i∉A) :
    canonicalNNLSWeights p ω (insert i A) (Function.update a i 0)=
      Function.update (canonicalNNLSWeights p ω A a) i 0 := by
  unfold canonicalNNLSWeights
  rw [nnls_insert_warm_point p A a i hi]
  funext j
  by_cases hj : j=i
  · subst j
    simp [Diagonal.weights,Projective.weights]
  · simp only [Diagonal.weights,Projective.weights,Function.update_of_ne hj]

theorem insert_zero_sum (A : Finset κ) (a : κ → ℝ) (i : κ) (hi : i∉A) :
    ∑ j∈insert i A,Function.update a i 0 j=∑ j∈A,a j := by
  rw [Finset.sum_insert hi]
  simp only [Function.update_self,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j≠i := fun he => hi (he ▸ hj)
  exact Function.update_of_ne hji _ _

end
end SPLP
