/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRunObservations
import SPLP.RunScalars

namespace SPLP
open Encoding
noncomputable section
variable {d : ℕ} {ι : Type} [DecidableEq ι]

theorem WarmObservation.stageScalar {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w : ι → ℝ} {x : ℝ} (h : WarmObservation p A w x) :
    StageScalar p A w x := by
  rcases h with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
  · exact .warm i hi
  · exact .coordinate .warm r

theorem ProjectionObservation.stageScalar {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w z : ι → ℝ} {x : ℝ}
    (hz : AffineProjectionOn p A z) (h : ProjectionObservation p A z x) :
    StageScalar p A w x := by
  rcases h with (⟨i,hi,rfl⟩ | ⟨r,rfl⟩) | rfl | ⟨i,hi,rfl⟩
  · exact .projection z hz i hi
  · exact .coordinate (.projection z hz) r
  · rw [← real_inner_self_eq_norm_sq]
    exact .inner (.projection z hz) (.projection z hz)
  · exact .inner (.vertex i hi) (.projection z hz)

theorem CorrectionObservation.stageScalar {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w z : ι → ℝ} {θ x : ℝ}
    (hz : AffineProjectionOn p A z) (hs : MaximalFeasibleStep A w z θ)
    (h : CorrectionObservation p A w z θ x) : StageScalar p A w x := by
  rcases h with rfl | ⟨i,hi,_,hne,rfl⟩ | (⟨i,hi,rfl⟩ | ⟨r,rfl⟩)
  · exact .step z hz _ hs
  · exact .ratio z hz i hi (sub_ne_zero.mpr hne)
  · exact .mixed z hz θ hs i hi
  · exact .coordinate (.mixed z hz θ hs) r

/-- Each observed scalar belongs to a stage of the same legal execution,
with unchanged endpoints, projection count, and vertex labels. -/
theorem MinorObservation.stageScalar {p : ι → EuclideanSpace ℝ (Fin d)}
    {A B : Finset ι} {w u : ι → ℝ} {n : ℕ} {x : ℝ}
    (h : MinorObservation p A w B u n x) :
    ∃ C v, MinorStage p A w B u n C v ∧ StageScalar p C v x := by
  induction h with
  | warm run hv => exact ⟨_,_,.first run,hv.stageScalar⟩
  | accept hz hp hv => exact ⟨_,_,.first (.accept hz hp),hv.stageScalar hz⟩
  | delete hz hb hs hd hn hv =>
    refine ⟨_,_,.first (.delete hz hb hs hd hn),?_⟩
    exact hv.elim (fun h => h.stageScalar hz) (fun h => h.stageScalar hz hs)
  | later hz hb hs hd hn _ ih =>
    obtain ⟨C,v,hvisit,hscalar⟩ := ih
    exact ⟨C,v,.after hz hb hs hd hn hvisit,hscalar⟩

theorem MajorObservation.runScalar {d N m : ℕ}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N)
    (hm : m < N) {x : ℝ}
    (h : MajorObservation oracle (run.corral m) (run.point m)
      (run.corral (m+1)) (run.point (m+1)) (run.minorCount m) x) : RunScalar run x := by
  obtain ⟨_,ι,hι,hd,p,w,A,u,hr,hp,hw,hs,hy,hzero,_,hobs,_,_⟩ := h
  obtain ⟨C,v,hvisit,hscalar⟩ := hobs.stageScalar
  exact .minor m hm ι p w hr hp hw hs hy hzero A u C v hvisit hscalar

end
end SPLP
