/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineProjectionRegisters
import SPLP.ProjectionReindex
import SPLP.WolfeDilation

namespace SPLP.AffineGramSolver
noncomputable section
open Encoding
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

def coordinateMap {d : ℕ} (c : Fin d ≃ ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ c.symm

def integerTransfer {d : ℕ} (c : Fin d ≃ ι) (D : ℕ) (hD : 0<D) :
    AffineNormTransfer (EuclideanSpace ℝ ι) (EuclideanSpace ℝ (Fin d)) where
  map := ((D : ℝ) • (coordinateMap c).toLinearMap).toAffineMap
  scale := (D : ℝ)^2
  offset := 0
  scale_pos := sq_pos_of_pos (by exact_mod_cast hD)
  inner_eq x y := by
    change inner ℝ ((D : ℝ) • coordinateMap c x) ((D : ℝ) • coordinateMap c y)=_
    rw [real_inner_smul_left,inner_smul_right,(coordinateMap c).inner_map_map]
    ring

theorem integerTransfer_apply {d : ℕ} (c : Fin d ≃ ι) (D : ℕ) (hD : 0<D)
    (x : EuclideanSpace ℝ ι) (r : Fin d) : (integerTransfer c D hD).map x r=(D : ℝ)*x (c r) := rfl

/-- A finite support can be relabelled for the solver and integer-scaled
without changing its actual affine projection or active coefficients. -/
theorem projection_on_support (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p)
    (A : Finset κ) {d n : ℕ} (c : Fin d ≃ ι) (e : Option (Fin n) ≃ A)
    (D H : ℕ) (hD : 0<D) (hint : ∀ i∈A,IntegerVectorBound ((D : ℝ) • p i) H) :
    ∃ (P : Matrix (Fin d) (Option (Fin n)) ℤ) (w : κ → ℝ),
      (∀ r j,(P r j).natAbs≤H) ∧
      (∀ r j,(P r j : ℝ)=(D : ℝ)*p (e j).val (c r)) ∧ AffineIndependent ℝ (intColumns P) ∧
      (∀ j,w (e j).val=weights P j) ∧ AffineProjectionOn p A w ∧
      (∀ i,i∉A → w i=0) ∧
      ∀ r,(rationalPoint P D r : ℝ)=weightedPoint p A w (c r) := by
  let f : Option (Fin n) → κ := fun j => (e j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hrange : Set.range f=(↑A : Set κ) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩;exact (e j).property
    · intro hi
      exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
  choose Z hZ using fun j : Option (Fin n) => hint (f j) (e j).property
  let P : Matrix (Fin d) (Option (Fin n)) ℤ := fun r j => Z j (c r)
  let T := integerTransfer c D hD
  have hP : intColumns P=T.map ∘ (p ∘ f) := by
    funext j
    ext r
    exact (hZ j (c r)).2
  have hpP : AffineIndependent ℝ (intColumns P) := by
    rw [hP]
    exact (hp.comp_embedding ⟨f,hf⟩).map' T.map T.injective
  let w : κ → ℝ := fun i => if hi : i∈A then weights P (e.symm ⟨i,hi⟩) else 0
  have hw (j : Option (Fin n)) : w (f j)=weights P j := by simp [w,f,(e j).property]
  have hproj : AffineProjectionOn (p ∘ f) Finset.univ (weights P) := by
    apply (T.projection_iff (p ∘ f) Finset.univ (weights P)).mp
    rw [← hP]
    exact projection P hpP
  have hwfun : w ∘ f=weights P := funext hw
  have hprojA : AffineProjectionOn p A w := by
    apply (affineProjection_indexing_iff p f hf A hrange w).mp
    rwa [hwfun]
  refine ⟨P,w,fun r j => (hZ j (c r)).1,fun r j => (hZ j (c r)).2,hpP,hw,hprojA,?_,?_⟩
  · intro i hi;simp [w,hi]
  · intro r
    have hy := T.weightedPoint (p ∘ f) Finset.univ (weights P) (weights_sum P)
    rw [← hP,← hwfun,weightedPoint_indexing p f hf A hrange w] at hy
    have hval := congrArg (fun y : EuclideanSpace ℝ (Fin d) => y r) hy
    have hsum : (∑ j,(P r j : ℝ)*weights P j)=(D : ℝ)*weightedPoint p A w (c r) := by
      simpa only [weightedPoint,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
        smul_eq_mul,intColumns,WithLp.ofLp_toLp,hw,Function.comp_apply,integerTransfer_apply,
        T,mul_comm] using hval
    simp only [rationalPoint,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
      rationalWeights_cast,Rat.cast_natCast,hsum]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')

end
end SPLP.AffineGramSolver
