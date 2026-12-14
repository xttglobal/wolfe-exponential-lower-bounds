/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ObservationStageScalars
import SPLP.InputEncoding

namespace SPLP
open Encoding
noncomputable section

/-- Completed observations include every corral listing and the final oracle
test. The fresh affine bound also applies at initialization and termination. -/
theorem WolfeRun.completed_observation_encoding {d N H c : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hc : 2 ≤ c) (hd : 1 ≤ d) (hH : 1 ≤ H) (hHc : H ≤ c^d)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    {m : ℕ} (hm : m ≤ N) {x : ℝ}
    (hx : CompletedObservation oracle start (run.corral m) (run.point m) x) :
    FractionBound x (scalarHeight c d) := by
  classical
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hnum := short_stage_heights hc hd hHc
  have hproj : projectionBound d H ≤ stageHeight c d := hnum.1.trans hnum.2.1
  have hsmall : H ≤ stageHeight c d := hHc.trans
    (pow_le_pow_right₀ (by omega : 1 ≤ c) (by
      have : d ≤ d^2 := by nlinarith
      omega))
  have hy0 : CommonFractionBound (fun i => run.point m i) (projectionBound d H) := by
    simpa only [Fintype.card_fin] using run.completed_encoding hH hstart horacle hm
  have hy : CommonFractionBound (fun i => run.point m i) (stageHeight c d) :=
    hy0.mono hproj
  have hv {v : EuclideanSpace ℝ (Fin d)} (h : IntegerVectorBound v H) :
      CommonFractionBound (fun i => v i) (stageHeight c d) := (h.common hH).mono hsmall
  have hdot {v : EuclideanSpace ℝ (Fin d)}
      (h : CommonFractionBound (fun i => v i) (stageHeight c d)) :
      FractionBound (inner ℝ v (run.point m)) (d * stageHeight c d * stageHeight c d) := by
    simpa only [Fintype.card_fin] using h.inner hy
  have hb := scalar_heights hc hd
  cases hx with
  | coordinate r => exact (hy.coordinate r).mono hb.1
  | norm =>
    rw [← real_inner_self_eq_norm_sq]
    exact (hdot hy).mono hb.2.1
  | corralInner v hv' =>
    exact (hdot (hv (run.integer_vertices hstart horacle hm v hv'))).mono hb.2.1
  | oracleInner => exact (hdot (hv (horacle _))).mono hb.2.1
  | columnInner =>
    rw [inner_sub_left]
    exact ((hdot (hv hstart)).sub (hdot (hv (horacle _)))).mono
      (by simpa only [pow_two,Nat.mul_assoc] using hb.2.2)
  | gap =>
    rw [← real_inner_self_eq_norm_sq]
    exact ((hdot hy).sub (hdot (hv (horacle _)))).mono
      (by simpa only [pow_two,Nat.mul_assoc] using hb.2.2)
  | coefficient p A w hp hr hs hpoint i hi =>
    have hz : AffineProjectionOn p A w := by
      refine ⟨hs,?_⟩
      rw [hr,hpoint]
      exact run.affine_minimum hm
    have hint : ∀ j ∈ A, IntegerVectorBound (p j) H := by
      intro j hj
      exact run.integer_vertices hstart horacle hm (p j) (hr ▸ ⟨j,hj,rfl⟩)
    have he := (projection_on_encoding hH hint (hp.subtype (↑A : Set _)) hz).1.coordinate hi
    have he' : FractionBound (w i) (projectionBound d H) := by
      simpa only [Fintype.card_fin] using he
    exact he'.mono (hproj.trans hb.1)

/-- The general short-cycle bound covers the full exact-experiment observation
domain, not just a chosen trajectory or a subset of measured scalars. -/
theorem WolfeRun.observation_fraction_encoding {d N H c : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hc : 2 ≤ c) (hd : 1 ≤ d) (hH : 1 ≤ H) (hHc : H ≤ c^d)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    (hshort : ∀ m < N, run.minorCount m ≤ 2) {x : ℝ} (hx : RunObservation run x) :
    FractionBound x (scalarHeight c d) := by
  rcases hx with ⟨m,hm,hobs⟩ | ⟨m,hm,hobs⟩
  · exact run.completed_observation_encoding hc hd hH hHc hstart horacle hm hobs
  · simpa only [Fintype.card_fin] using run.scalar_encoding hc (by simpa) hH
      (by simpa) hstart horacle hshort (hobs.runScalar run hm)

theorem WolfeRun.observation_binary_encoding {d N H c : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hc : 2 ≤ c) (hd : 1 ≤ d) (hH : 1 ≤ H) (hHc : H ≤ c^d)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    (hshort : ∀ m < N, run.minorCount m ≤ 2) {x : ℝ} (hx : RunObservation run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 1600 * (c.log2+1) * d^2+3 := by
  have he : 2 * (c.log2+1) * (800*d^2)+3 = 1600 * (c.log2+1) * d^2+3 := by ring
  simpa only [he] using
    (run.observation_fraction_encoding hc hd hH hHc hstart horacle hshort hx).binary_encoding
      (le_refl (c^(800*d^2)))

end
end SPLP
