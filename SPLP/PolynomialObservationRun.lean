/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialObservationStage

namespace SPLP
open Encoding
noncomputable section

theorem WolfeRun.completed_observation_polynomial {d N H K : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hd : 1 ≤ d) (hH : 1 ≤ H) (hHK : H ≤ K) (hRK : projectionBound d H ≤ K)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    {m : ℕ} (hm : m ≤ N) {x : ℝ}
    (hx : CompletedObservation oracle start (run.corral m) (run.point m) x) :
    FractionBound x (observationScalarPolynomial d K) := by
  classical
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hy0 : CommonFractionBound (fun i => run.point m i) (projectionBound d H) := by
    simpa only [Fintype.card_fin] using run.completed_encoding hH hstart horacle hm
  have hy := hy0.mono hRK
  have hv {v : EuclideanSpace ℝ (Fin d)} (h : IntegerVectorBound v H) :
      CommonFractionBound (fun i => v i) K := (h.common hH).mono hHK
  have hdot {v : EuclideanSpace ℝ (Fin d)} (h : CommonFractionBound (fun i => v i) K) :
      FractionBound (inner ℝ v (run.point m)) (d*K*K) := by
    simpa only [Fintype.card_fin] using h.inner hy
  have hK : K ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  have hP : d*K*K ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  have hS : 2*(d*K*K)^2 ≤ observationScalarPolynomial d K := by unfold observationScalarPolynomial; omega
  cases hx with
  | coordinate r => exact (hy.coordinate r).mono hK
  | norm =>
    rw [← real_inner_self_eq_norm_sq]
    exact (hdot hy).mono hP
  | corralInner v hv' =>
    exact (hdot (hv (run.integer_vertices hstart horacle hm v hv'))).mono hP
  | oracleInner => exact (hdot (hv (horacle _))).mono hP
  | columnInner =>
    rw [inner_sub_left]
    exact ((hdot (hv hstart)).sub (hdot (hv (horacle _)))).mono
      (by simpa only [pow_two,Nat.mul_assoc] using hS)
  | gap =>
    rw [← real_inner_self_eq_norm_sq]
    exact ((hdot hy).sub (hdot (hv (horacle _)))).mono
      (by simpa only [pow_two,Nat.mul_assoc] using hS)
  | coefficient p A w hp hr hs hpoint i hi =>
    have hz : AffineProjectionOn p A w := by
      refine ⟨hs,?_⟩
      rw [hr,hpoint]
      exact run.affine_minimum hm
    have hint : ∀ j ∈ A, IntegerVectorBound (p j) H := by
      intro j hj
      exact run.integer_vertices hstart horacle hm (p j) (hr ▸ ⟨j,hj,rfl⟩)
    have he := (projection_on_encoding hH hint (hp.subtype (↑A : Set _)) hz).1.coordinate hi
    simp only [Fintype.card_fin] at he
    exact he.mono (hRK.trans hK)

/-- A fixed polynomial in d, H, and R=(d+1)HB bounds every observation of
every legal short-cycle run. No exponent depends on the number of cycles. -/
theorem WolfeRun.observation_polynomial_encoding {d N H : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hd : 1 ≤ d) (hH : 1 ≤ H)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    (hshort : ∀ m < N, run.minorCount m ≤ 2) {x : ℝ} (hx : RunObservation run x) :
    FractionBound x (observationScalarPolynomial d
      (observationStagePolynomial d H (projectionBound d H))) := by
  have hb := observationStagePolynomial_bounds d H (projectionBound d H)
  rcases hx with ⟨m,hm,hobs⟩ | ⟨m,hm,hobs⟩
  · exact run.completed_observation_polynomial hd hH hb.2.2.2.2.2.2 hb.1 hstart horacle hm hobs
  · obtain ⟨_,ι,hι,hdec,p,w,A,u,hr,hp,hw,hs,hy,hzero,_,hobs,_,_⟩ := hobs
    obtain ⟨C,v,hvisit,hscalar⟩ := hobs.stageScalar
    have hint : ∀ i ∈ (Finset.univ : Finset ι), IntegerVectorBound (p i) H := by
      intro i _
      have hi : p i ∈ insert (oracle (run.point m)) (run.corral m) := hr ▸ Set.mem_range_self i
      rcases hi with hi | hi
      · rw [hi]; exact horacle _
      · exact run.integer_vertices hstart horacle hm.le _ hi
    have hwe : CommonFractionBound w (projectionBound d H) := by
      simpa only [Fintype.card_fin] using run.warm_encoding hH hstart horacle hm p w hr hp hs hy hzero
    have he := minor_stage_polynomial_encoding hH hint hp (hwe.comp Subtype.val)
      (fun i _ => hw i) (hshort m hm) hvisit
    exact he.scalar_polynomial hd
      (fun i hi => ((hint i (hvisit.subset hi)).common hH).mono hb.2.2.2.2.2.2) hscalar

end
end SPLP
