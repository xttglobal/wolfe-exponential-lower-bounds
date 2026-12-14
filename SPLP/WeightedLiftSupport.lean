/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WeightedLiftUniqueness

namespace SPLP.Lift
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

/-- Physical uniqueness of a weighted lifted projection on any finite
maintained support, including supports obtained after deletions. -/
theorem weighted_projection_point_on (p : κ → EuclideanSpace ℝ ι) (A : Finset κ)
    (a : κ → ℝ) (ha : AffineProjectionOn p A a) (ω : κ → ℝ) (hω : ∀ i,0<ω i)
    (X : κ → ℝ)
    (hX : LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target A X) :
    weightedPoint (Diagonal.columns ω (column ∘ p)) A X=spanPoint (weightedPoint p A a) := by
  classical
  let pA : A → EuclideanSpace ℝ ι := fun i => p i.val
  let ωA : A → ℝ := fun i => ω i.val
  have hs : ∑ i : A,a i.val=1 := by
    rw [Finset.sum_coe_sort A a]
    exact ha.1
  have hpoint : (∑ i : A,a i.val • pA i)=weightedPoint p A a :=
    Finset.sum_coe_sort A (fun i => a i • p i)
  have hr : Set.range pA=maintainedSet p A := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hm : ∀ x∈affineSpan ℝ (Set.range pA),‖weightedPoint p A a‖≤‖x‖ := by
    rw [hr]
    exact ha.2
  have hXpoint : weightedPoint (Diagonal.columns ωA (column ∘ pA)) Finset.univ (fun i : A => X i.val)=
      weightedPoint (Diagonal.columns ω (column ∘ p)) A X :=
    Finset.sum_coe_sort A (fun i => X i • (ω i • column (p i)))
  have hXA : LeastSquaresProjectionOn (Diagonal.columns ωA (column ∘ pA)) target Finset.univ
      (fun i : A => X i.val) := by
    intro z
    let Z : κ → ℝ := fun i => if hi : i∈A then z ⟨i,hi⟩ else 0
    have hZ : weightedPoint (Diagonal.columns ω (column ∘ p)) A Z=
        weightedPoint (Diagonal.columns ωA (column ∘ pA)) Finset.univ z := by
      symm
      calc
        _ = ∑ i : A,Z i.val • (ω i.val • column (p i.val)) := by
          simp only [weightedPoint,Diagonal.columns,Function.comp_apply,pA,ωA]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Z,dif_pos i.property]
        _ = _ := Finset.sum_coe_sort A (fun i => Z i • (ω i • column (p i)))
    have h := hX Z
    rw [hZ,← hXpoint] at h
    exact h
  have h := weighted_projection_point pA (fun i : A => a i.val) hs hpoint hm ωA
    (fun i => hω i.val) (fun i : A => X i.val) hXA
  rwa [hXpoint] at h

/-- On an independent family, the exact weighted least-squares coefficients
are forced as well as the physical point. Outside the maintained support no
coefficient claim is needed. -/
theorem weighted_projection_coefficients_on [Fintype κ]
    (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p) (A : Finset κ)
    (a : κ → ℝ) (ha : AffineProjectionOn p A a) (ω : κ → ℝ) (hω : ∀ i,0<ω i)
    (X : κ → ℝ)
    (hX : LeastSquaresProjectionOn (Diagonal.columns ω (column ∘ p)) target A X) :
    ∀ i∈A,X i=scale (weightedPoint p A a)*a i/ω i := by
  classical
  let y := weightedPoint p A a
  have hx := weighted_projection_point_on p A a ha ω hω X hX
  have hy := weighted_lifted_point p ha.1
  have hcomb : (∑ i : A,(ω i.val*X i.val) • column (p i.val))=
      ∑ i : A,(scale y*a i.val) • column (p i.val) := by
    rw [Finset.sum_coe_sort A (fun i => (ω i*X i) • column (p i)),
      Finset.sum_coe_sort A (fun i => (scale y*a i) • column (p i))]
    change weightedPoint (column ∘ p) A (fun i => ω i*X i)=
      weightedPoint (column ∘ p) A (Projective.weights (scale y) a)
    calc
      _ = weightedPoint (Diagonal.columns ω (column ∘ p)) A X := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Diagonal.columns,Function.comp_apply,smul_smul,mul_comm]
      _ = spanPoint y := hx
      _ = _ := hy.symm
  have he := (columns_independent (fun i : A => p i.val)
    (hp.subtype (↑A : Set κ))).fintypeLinearCombination_injective hcomb
  intro i hi
  have hi' := congrFun he ⟨i,hi⟩
  apply (eq_div_iff (hω i).ne').mpr
  nlinarith only [hi']

end
end SPLP.Lift
