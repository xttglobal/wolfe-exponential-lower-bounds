/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSExecution

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- The next complete major update depends only on the maintained
coefficients, not on arbitrary stored values at inactive indices. -/
theorem NNLSMajorStep.warm_congr {p : κ → E} {b : E} {A B : Finset κ}
    {w u : κ → ℝ} {path : List (Finset κ)} (run : NNLSMajorStep p b A w B u path)
    (w' : κ → ℝ) (hw : ∀ i∈A,w' i=w i) : NNLSMajorStep p b A w' B u path := by
  have hp : weightedPoint p A w'=weightedPoint p A w :=
    Finset.sum_congr rfl (fun i hi => by rw [hw i hi])
  have hg (i : κ) : nnlsGradient p b A w' i=nnlsGradient p b A w i := by
    simp only [nnlsGradient,hp]
  obtain ⟨i,hi,hneg,hmin,hcorr⟩ := run
  refine ⟨i,hi,by rw [hg];exact hneg,?_,?_⟩
  · intro j
    rw [hg,hg]
    exact hmin j
  · apply hcorr.warm_congr (Function.update w' i 0)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j≠i := fun he => hi (he ▸ hj)
      simp only [Function.update_of_ne hji,hw j hj]

end
end SPLP
