/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorGeometry
import SPLP.CorrectionEncoding

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

omit [DecidableEq κ] in
theorem weightedPoint_mix (p : κ → E) (A : Finset κ) (w z : κ → ℝ) (θ : ℝ) :
    weightedPoint p A (mixWeights w z θ) = (1-θ) • weightedPoint p A w + θ • weightedPoint p A z := by
  simp only [weightedPoint,mixWeights,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

theorem AllowedDeletion.weightedPoint_sdiff {A D : Finset κ} {w : κ → ℝ}
    (hD : AllowedDeletion A w D) (p : κ → E) : weightedPoint p (A \ D) w = weightedPoint p A w := by
  apply Finset.sum_subset Finset.sdiff_subset
  intro i hi hin
  have hiD : i ∈ D := by simpa only [Finset.mem_sdiff,hi,true_and,not_not] using hin
  rw [(Finset.mem_filter.mp (hD.2.1 hiD)).2,zero_smul]

omit [DecidableEq κ] in
theorem residual_mix (p : κ → E) (b : E) (A : Finset κ) (w z : κ → ℝ) (θ : ℝ) :
    weightedPoint p A (mixWeights w z θ)-b =
      (1-θ) • (weightedPoint p A w-b) + θ • (weightedPoint p A z-b) := by
  rw [weightedPoint_mix]
  simp only [smul_sub,sub_smul,one_smul]
  abel

omit [DecidableEq κ] in
theorem residual_mix_norm_le (p : κ → E) (b : E) (A : Finset κ) (w z : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ‖weightedPoint p A (mixWeights w z θ)-b‖ ≤
      (1-θ)*‖weightedPoint p A w-b‖ + θ*‖weightedPoint p A z-b‖ := by
  rw [residual_mix]
  have h := norm_add_le ((1-θ) • (weightedPoint p A w-b)) (θ • (weightedPoint p A z-b))
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,
    abs_of_nonneg (sub_nonneg.mpr hθ.2)] using h

/-- Every legal least-squares correction weakly decreases the objective,
even if a ratio step has length zero or the projection has tied zeros. -/
theorem CorrectionPath.nnls_norm_le {p : κ → E} {b : E} {A B : Finset κ}
    {w u : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath (LeastSquaresProjectionOn p b) A w B u path) :
    ‖weightedPoint p B u-b‖ ≤ ‖weightedPoint p A w-b‖ := by
  induction run with
  | accept hz _ => exact hz _
  | @delete A w z θ D B u path hz _ hθ hD next ih =>
    rw [hD.weightedPoint_sdiff p] at ih
    have hm := residual_mix_norm_le p b A w z ⟨hθ.1,hθ.2.1⟩
    have hp := mul_le_mul_of_nonneg_left (hz w) hθ.1
    linarith

/-- An improving column has a strictly positive coefficient in every
projection on the enlarged subset. This fact rules out a zero first ratio
step when all previous active coefficients are positive. -/
theorem nnls_entering_projection_pos {p : κ → E} {b : E} {A : Finset κ} {w z : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) (i : κ) (hi : i ∉ A)
    (hg : nnlsGradient p b A w i < 0)
    (hz : LeastSquaresProjectionOn p b (insert i A) z) :
    0 < z i ∧ ‖weightedPoint p (insert i A) z-b‖ < ‖weightedPoint p A w-b‖ := by
  let x := weightedPoint p A w-b
  let y := weightedPoint p (insert i A) z-b
  have hnx : ∀ j ∈ A, inner ℝ (p j) x = 0 := Anchor.normal_on hw
  have hny : ∀ j ∈ insert i A, inner ℝ (p j) y = 0 := Anchor.normal_on hz
  have hdiff : y-x = weightedPoint p (insert i A) z-weightedPoint p A w := by dsimp [x,y]; abel
  have hdx : inner ℝ (y-x) x = z i * nnlsGradient p b A w i := by
    rw [hdiff,inner_sub_left]
    simp only [weightedPoint,sum_inner,real_inner_smul_left]
    rw [Finset.sum_insert hi]
    have hz0 : ∑ j ∈ A, z j * inner ℝ (p j) x = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hnx j hj,mul_zero]
    have hw0 : ∑ j ∈ A, w j * inner ℝ (p j) x = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hnx j hj,mul_zero]
    rw [hz0,hw0,add_zero,sub_zero]
    rfl
  have hdy : inner ℝ (y-x) y = 0 := by
    rw [hdiff,inner_sub_left]
    simp only [weightedPoint,sum_inner,real_inner_smul_left]
    have h₁ : ∑ j ∈ insert i A, z j * inner ℝ (p j) y = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hny j hj,mul_zero]
    have h₂ : ∑ j ∈ A, w j * inner ℝ (p j) y = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hny j (Finset.mem_insert_of_mem hj),mul_zero]
    rw [h₁,h₂,sub_zero]
  have hne : y ≠ x := by
    intro he
    have hn := hny i (Finset.mem_insert_self _ _)
    rw [he] at hn
    change nnlsGradient p b A w i = 0 at hn
    linarith
  have hdpos : 0 < ‖y-x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖y-x‖^2 = -(z i * nnlsGradient p b A w i) := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,hdy,hdx,zero_sub]
  have hzi : 0 < z i := by nlinarith
  have hpy : inner ℝ x y = ‖y‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hdy
    linarith
  have hnorm : ‖y‖^2 + ‖x-y‖^2 ≤ ‖x‖^2 := norm_sq_add_distance_le hpy.ge
  have hdpos' : 0 < ‖x-y‖^2 := by rw [norm_sub_rev]; exact hdpos
  refine ⟨hzi,?_⟩
  change ‖y‖ < ‖x‖
  nlinarith [norm_nonneg x,norm_nonneg y]

theorem nnls_first_step_pos {A : Finset κ} {w z : κ → ℝ} {i : κ} {θ : ℝ}
    (hw : ∀ j ∈ A, 0 < w j) (hzi : 0 < z i)
    (hθ : MaximalFeasibleStep (insert i A) (Function.update w i 0) z θ) : 0 < θ := by
  have hnonneg : ∀ j ∈ insert i A, 0 ≤ Function.update w i 0 j := by
    intro j hj
    by_cases he : j=i
    · subst j; simp
    · rw [Function.update_of_ne he]
      exact (hw j ((Finset.mem_insert.mp hj).resolve_left he)).le
  rcases hθ.eq_one_or_ratio hnonneg with he | ⟨j,hj,hzj,he⟩
  · rw [he]; norm_num
  · have hji : j ≠ i := by intro h; subst j; simp only [Function.update_self] at hzj; linarith
    have hwj : 0 < Function.update w i 0 j := by
      rw [Function.update_of_ne hji]
      exact hw j ((Finset.mem_insert.mp hj).resolve_left hji)
    rw [he]
    exact div_pos hwj (sub_pos.mpr hzj)

/-- Strict descent for every actual NNLS major step from a stable state.
No reference trajectory or eventual termination is assumed. -/
theorem NNLSMajorStep.norm_lt {p : κ → E} {b : E} {A B : Finset κ} {w u : κ → ℝ}
    {path : List (Finset κ)} (run : NNLSMajorStep p b A w B u path)
    (hw : LeastSquaresProjectionOn p b A w) (hpos : ∀ j ∈ A, 0 < w j) :
    ‖weightedPoint p B u-b‖ < ‖weightedPoint p A w-b‖ := by
  obtain ⟨i,hi,hg,_,hcorr⟩ := run
  cases hcorr with
  | accept hz _ => exact (nnls_entering_projection_pos hw i hi hg hz).2
  | @delete _ _ z θ D B u path hz _ hθ hD next =>
    have hz' := nnls_entering_projection_pos hw i hi hg hz
    have ht := nnls_first_step_pos hpos hz'.1 hθ
    have hn := next.nnls_norm_le
    rw [hD.weightedPoint_sdiff p] at hn
    have hm := residual_mix_norm_le p b (insert i A) (Function.update w i 0) z ⟨hθ.1,hθ.2.1⟩
    rw [nnls_insert_warm_point p A w i hi] at hm
    have hh := mul_lt_mul_of_pos_left hz'.2 ht
    linarith

end
end SPLP
