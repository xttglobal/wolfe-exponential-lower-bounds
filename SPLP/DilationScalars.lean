/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeDilation

namespace SPLP.Dilation
noncomputable section
open Encoding
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

theorem stagePoint_map (r : ℝ) (hr : r ≠ 0)
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : StagePoint p A w x) : StagePoint (fun i => r • p i) A w (r • x) := by
  cases hx with
  | warm => rw [← weightedPoint]; exact .warm
  | vertex i hi => exact .vertex i hi
  | projection z hz =>
    rw [← weightedPoint]
    exact .projection z (((transfer r hr).projection_iff _ _ _).mpr hz)
  | mixed z hz θ hθ =>
    rw [← weightedPoint]
    exact .mixed z (((transfer r hr).projection_iff _ _ _).mpr hz) θ hθ

/-- Coefficients and ratios have dilation degree zero, point coordinates
have degree one, and inner products and squared norms degree two. -/
theorem stageScalar_map (r : ℝ) (hr : r ≠ 0)
    {p : κ → EuclideanSpace ℝ ι} {A : Finset κ} {w : κ → ℝ} {x : ℝ}
    (hx : StageScalar p A w x) :
    ∃ a : ℕ, a ≤ 2 ∧ StageScalar (fun i => r • p i) A w (r^a*x) := by
  cases hx with
  | warm i hi => exact ⟨0,by omega,by simpa using (StageScalar.warm (p := fun i => r • p i) (w := w) i hi)⟩
  | projection z hz i hi =>
    exact ⟨0,by omega,by simpa only [pow_zero,one_mul,Function.comp_def,transfer_apply] using StageScalar.projection z (((transfer r hr).projection_iff _ _ _).mpr hz) i hi⟩
  | ratio z hz i hi hne =>
    exact ⟨0,by omega,by simpa only [pow_zero,one_mul,Function.comp_def,transfer_apply] using StageScalar.ratio z (((transfer r hr).projection_iff _ _ _).mpr hz) i hi hne⟩
  | @step z hz θ hθ =>
    exact ⟨0,by omega,by simpa only [pow_zero,one_mul,Function.comp_def,transfer_apply] using StageScalar.step z (((transfer r hr).projection_iff _ _ _).mpr hz) _ hθ⟩
  | mixed z hz θ hθ i hi =>
    exact ⟨0,by omega,by simpa only [pow_zero,one_mul,Function.comp_def,transfer_apply] using StageScalar.mixed z (((transfer r hr).projection_iff _ _ _).mpr hz) θ hθ i hi⟩
  | coordinate hx i =>
    exact ⟨1,by omega,by simpa only [pow_one,PiLp.smul_apply,smul_eq_mul] using
      StageScalar.coordinate (stagePoint_map r hr hx) i⟩
  | inner hx hy =>
    refine ⟨2,le_rfl,?_⟩
    have h := StageScalar.inner (stagePoint_map r hr hx) (stagePoint_map r hr hy)
    convert h using 1
    rw [real_inner_smul_left,inner_smul_right]
    ring
  | @residual x y hx hy =>
    refine ⟨2,le_rfl,?_⟩
    have h := StageScalar.residual (stagePoint_map r hr hx) (stagePoint_map r hr hy)
    convert h using 1
    rw [real_inner_smul_left,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

/-- Every scalar from every admissible realization of the original run
occurs in its dilated run with its appropriate degree. -/
theorem runScalar_map (r : ℝ) (hr : r ≠ 0)
    {o : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {start : EuclideanSpace ℝ ι} {N : ℕ}
    (run : WolfeRun o start N) {x : ℝ} (hx : RunScalar run x) :
    ∃ a : ℕ, a ≤ 2 ∧ RunScalar (mapRun r hr run) (r^a*x) := by
  cases hx with
  | coordinate m hm i =>
    exact ⟨1,by omega,by simpa only [mapRun_point,pow_one,PiLp.smul_apply,smul_eq_mul] using
      RunScalar.coordinate (run := mapRun r hr run) m hm i⟩
  | oracleCoordinate m hm i =>
    refine ⟨1,by omega,?_⟩
    have h := RunScalar.oracleCoordinate (run := mapRun r hr run) m hm i
    simpa only [mapRun_point,oracle,smul_smul,inv_mul_cancel₀ hr,one_smul,
      pow_one,PiLp.smul_apply,smul_eq_mul] using h
  | normSq m hm =>
    refine ⟨2,le_rfl,?_⟩
    simpa only [mapRun_point,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using
      RunScalar.normSq (run := mapRun r hr run) m hm
  | oracleInner m hm =>
    refine ⟨2,le_rfl,?_⟩
    have h := RunScalar.oracleInner (run := mapRun r hr run) m hm
    simp only [mapRun_point,oracle,smul_smul,inv_mul_cancel₀ hr,one_smul,
      real_inner_smul_left,inner_smul_right] at h
    convert h using 1
    ring
  | residual m hm =>
    refine ⟨2,le_rfl,?_⟩
    have h := RunScalar.residual (run := mapRun r hr run) m hm
    simp only [mapRun_point,oracle,smul_smul,inv_mul_cancel₀ hr,one_smul,
      real_inner_smul_left,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    convert h using 1
    ring
  | @minor m hm κ hκ hdec p w hpr hp hw0 hs hw hz B u C v hvisit x hx =>
    obtain ⟨a,ha,hax⟩ := stageScalar_map r hr hx
    refine ⟨a,ha,?_⟩
    apply RunScalar.minor (run := mapRun r hr run) m hm κ (fun i => r • p i) w
      ?_ (hp.map' (transfer r hr).map (transfer r hr).injective) hw0 hs ?_ ?_ B u C v
      ((transfer r hr).minorStage_map hvisit) hax
    · change Set.range ((transfer r hr).map ∘ p) = _
      rw [Set.range_comp,hpr,Set.image_insert_eq]
      change insert ((transfer r hr).map (o (run.point m)))
        ((transfer r hr).map '' run.corral m) =
        insert (oracle r o ((transfer r hr).map (run.point m))) _
      rw [oracle_commutes]
      rfl
    · rw [weightedPoint,hw,mapRun_point]
    · intro i hi
      apply hz i
      apply (transfer r hr).injective
      change r • p i = r • o (run.point m)
      simpa only [mapRun_point,oracle,smul_smul,inv_mul_cancel₀ hr,one_smul] using hi

end
end SPLP.Dilation
