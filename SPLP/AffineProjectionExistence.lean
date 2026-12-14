/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WeightedLiftSupport
import Mathlib.Geometry.Euclidean.Projection

namespace SPLP
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

/-- Every nonempty finite Euclidean family has actual affine projection
coefficients. No independence, positivity, or supplied projection certificate
is assumed. -/
theorem affineProjectionOn_exists (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (hA : A.Nonempty) :
    ∃ w,AffineProjectionOn p A w := by
  classical
  let S := affineSpan ℝ (maintainedSet p A)
  have hi : p hA.choose∈S := subset_affineSpan ℝ _ ⟨hA.choose,hA.choose_spec,rfl⟩
  letI : Nonempty S := ⟨⟨_,hi⟩⟩
  let y : EuclideanSpace ℝ ι := EuclideanGeometry.orthogonalProjection S 0
  have hy : y∈S := EuclideanGeometry.orthogonalProjection_mem 0
  have hm : ∀ v∈S,‖y‖≤‖v‖ := by
    intro v hv
    have hh := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      (s := S) (0 : EuclideanSpace ℝ ι) hv
    change dist v 0*dist v 0=dist v y*dist v y+dist 0 y*dist 0 y at hh
    simp only [dist_zero_right,dist_zero_left] at hh
    nlinarith [norm_nonneg v,norm_nonneg y,sq_nonneg (dist v y)]
  let pA : A → EuclideanSpace ℝ ι := fun i => p i.val
  have hr : Set.range pA=maintainedSet p A := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  have hyA : y∈affineSpan ℝ (Set.range pA) := by rw [hr];exact hy
  obtain ⟨u,hs,hu⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hyA
  let w : κ → ℝ := fun i => if hi : i∈A then u ⟨i,hi⟩ else 0
  have hwu (i : A) : w i.val=u i := by simp [w,i.property]
  have hsum : ∑ i∈A,w i=1 := by
    rw [← Finset.sum_coe_sort A w]
    simpa only [hwu] using hs
  have hpoint : weightedPoint p A w=y := by
    rw [weightedPoint,← Finset.sum_coe_sort A (fun i => w i • p i)]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hu
    simpa only [hwu,pA] using hu.symm
  exact ⟨w,hsum,fun v hv => hpoint.symm ▸ hm v hv⟩

omit [DecidableEq κ] in
/-- Every actual affine projection is the unique minimizing point. -/
theorem AffineProjectionOn.unique_point (p : κ → EuclideanSpace ℝ ι) {A : Finset κ} {w : κ → ℝ}
    (hw : AffineProjectionOn p A w) :
    ∀ v∈affineSpan ℝ (maintainedSet p A),‖v‖≤‖weightedPoint p A w‖ → v=weightedPoint p A w := by
  have hn := affine_minimum_inner _ (weightedPoint_mem_affineSpan hw.1) hw.2
  intro v hv hle
  have hh := norm_sq_add_distance_le (hn v hv).ge
  have hz : ‖v-weightedPoint p A w‖=0 := by
    nlinarith [norm_nonneg v,norm_nonneg (weightedPoint p A w),norm_nonneg (v-weightedPoint p A w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [DecidableEq κ] in
theorem affineProjectionOn_coefficients_unique (p : κ → EuclideanSpace ℝ ι)
    (hp : AffineIndependent ℝ p) {A : Finset κ} {w z : κ → ℝ}
    (hw : AffineProjectionOn p A w) (hz : AffineProjectionOn p A z) : ∀ i∈A,w i=z i :=
  projection_weights_eq hp hw hz.1 (hz.unique_point p)

end
end SPLP
