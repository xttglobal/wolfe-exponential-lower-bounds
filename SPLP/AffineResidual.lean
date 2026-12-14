/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace SPLP.Residual
noncomputable section
open Matrix
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ]

def vertices (u : E) (A : κ → E) : Option κ → E
  | none => u
  | some i => u-A i

def weights (a : κ → ℝ) : Option κ → ℝ
  | none => 1-∑ i, a i
  | some i => a i

def point (u : E) (A : κ → E) (a : κ → ℝ) : E := u-∑ i, a i • A i

theorem weights_sum (a : κ → ℝ) : ∑ i, weights a i = 1 := by
  rw [Fintype.sum_option]
  simp only [weights]
  ring

theorem weights_combination (u : E) (A : κ → E) (a : κ → ℝ) :
    ∑ i, weights a i • vertices u A i = point u A a := by
  rw [Fintype.sum_option]
  simp only [weights,vertices,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
    sub_smul,one_smul,point]
  abel

omit [Fintype κ] in
/-- Independent residual directions give an affinely independent anchored family. -/
theorem vertices_affineIndependent (u : E) {A : κ → E} (hA : LinearIndependent ℝ A) :
    AffineIndependent ℝ (vertices u A) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ none]
  let key : {i : Option κ // i ≠ none} → κ
    | ⟨none,h⟩ => False.elim (h rfl)
    | ⟨some j,_⟩ => j
  have hk : Function.Injective key := by
    rintro ⟨i | i,hi⟩ ⟨j | j,hj⟩ h
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    · exact Subtype.ext (congrArg some h)
  have h := hA.neg.comp key hk
  convert h using 1
  funext i
  rcases i with ⟨i | i,hi⟩
  · exact (hi rfl).elim
  · simp [vertices,vsub_eq_sub,key]

/-- The residual normal equations are exactly the actual Gram system. -/
theorem normal_iff (u : E) (A : κ → E) (a : κ → ℝ) :
    (∀ i, inner ℝ (A i) (point u A a) = 0) ↔
      Matrix.gram ℝ A *ᵥ a = fun i => inner ℝ (A i) u := by
  simp only [point,inner_sub_right,inner_sum,inner_smul_right,sub_eq_zero,
    funext_iff,Matrix.mulVec,dotProduct,Matrix.gram_apply]
  exact forall_congr' (fun _ => by simp [mul_comm,eq_comm])

/-- Existence and uniqueness of every finite independent residual normal system. -/
theorem normal_exists_unique (u : E) {A : κ → E} (hA : LinearIndependent ℝ A) :
    ∃! a : κ → ℝ, ∀ i, inner ℝ (A i) (point u A a) = 0 := by
  classical
  have hu : IsUnit (Matrix.gram ℝ A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.posDef_gram_of_linearIndependent hA).det_pos.ne')
  obtain ⟨a,ha⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu)
    (fun i => inner ℝ (A i) u)
  refine ⟨a,(normal_iff u A a).mpr ha,?_⟩
  intro b hb
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) ((normal_iff u A b).mp hb |>.trans ha.symm)

theorem point_stationarity (u : E) (A : κ → E) (a : κ → ℝ)
    (hn : ∀ i, inner ℝ (A i) (point u A a) = 0) :
    ‖point u A a‖^2 = inner ℝ u (point u A a) := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [point]
  simp only [inner_sub_left,sum_inner,inner_smul_left,hn,mul_zero,Finset.sum_const_zero,sub_zero]

theorem vertex_stationarity (u : E) (A : κ → E) (a : κ → ℝ)
    (hn : ∀ i, inner ℝ (A i) (point u A a) = 0) (i : Option κ) :
    inner ℝ (vertices u A i) (point u A a) = ‖point u A a‖^2 := by
  cases i with
  | none => exact (point_stationarity u A a hn).symm
  | some i => simp only [vertices,inner_sub_left,hn,sub_zero,point_stationarity u A a hn]

/-- The normal system gives the unique actual minimum over the affine hull. -/
theorem affine_minimum (u : E) (A : κ → E) (a : κ → ℝ)
    (hn : ∀ i, inner ℝ (A i) (point u A a) = 0) :
    point u A a ∈ affineSpan ℝ (Set.range (vertices u A)) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (vertices u A)), ‖point u A a‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ (Set.range (vertices u A)),
      ‖v‖ ≤ ‖point u A a‖ → v = point u A a) := by
  classical
  have hs := weights_sum a
  have hm := weightedPoint_mem_affineSpan (p := vertices u A) (A := Finset.univ) hs
  have hmem : point u A a ∈ affineSpan ℝ (Set.range (vertices u A)) := by
    simpa only [weightedPoint,weights_combination,maintainedSet,Finset.coe_univ,Set.image_univ] using hm
  have hinner : ∀ v ∈ affineSpan ℝ (Set.range (vertices u A)),
      inner ℝ v (point u A a) = ‖point u A a‖^2 := by
    intro v hv
    apply affineSpan_induction (p := fun v => inner ℝ v (point u A a) = ‖point u A a‖^2) hv
    · rintro v ⟨i,rfl⟩
      exact vertex_stationarity u A a hn i
    · intro r v x w hv hx hw
      simp only [vsub_eq_sub,vadd_eq_add,inner_add_left,inner_smul_left,inner_sub_left,
        hv,hx,hw,sub_self,mul_zero,zero_add]
  refine ⟨hmem,?_,?_⟩
  · intro v hv
    have h := norm_sq_add_distance_le (hinner v hv).ge
    nlinarith [sq_nonneg ‖v-point u A a‖,norm_nonneg v,norm_nonneg (point u A a)]
  · intro v hv hnorm
    have h := norm_sq_add_distance_le (hinner v hv).ge
    have he : ‖v-point u A a‖ = 0 := by
      nlinarith [norm_nonneg (v-point u A a),norm_nonneg v,norm_nonneg (point u A a)]
    exact sub_eq_zero.mp (norm_eq_zero.mp he)

/-- Corral membership is exactly strict positivity of all computed coefficients. -/
theorem corral_iff (u : E) {A : κ → E} (hA : LinearIndependent ℝ A) (a : κ → ℝ)
    (hn : ∀ i, inner ℝ (A i) (point u A a) = 0) :
    IsCorralAt (Set.range (vertices u A)) (point u A a) ↔ ∀ i, 0 < weights a i := by
  classical
  have hp := vertices_affineIndependent u hA
  constructor
  · intro hc
    have hc' : IsCorralAt (maintainedSet (vertices u A) Finset.univ) (point u A a) := by
      simpa only [maintainedSet,Finset.coe_univ,Set.image_univ] using hc
    obtain ⟨w,hw,hs,hpoint,_⟩ := hc'.reindex hp.injective
    intro i
    have he := hp.eq_of_sum_eq_sum (hs.trans (weights_sum a).symm)
      (hpoint.trans (weights_combination u A a).symm) i (Finset.mem_univ _)
    rw [← he]
    exact hw i (Finset.mem_univ _)
  · intro hw
    exact ⟨Option κ,inferInstance,vertices u A,weights a,rfl,hp,hw,weights_sum a,
      weights_combination u A a,affine_minimum u A a hn⟩

end
end SPLP.Residual
