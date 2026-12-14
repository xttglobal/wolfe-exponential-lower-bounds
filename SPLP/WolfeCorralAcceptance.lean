/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRun

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the enlarged set already is a corral, every legal major-cycle
realization accepts its affine minimum in one projection. -/
theorem WolfeMajorCycle.unique_at_corral {o : E → E} {C C' : Set E} {y z y' : E} {n : ℕ}
    (hc : IsCorralAt (insert (o y) C) z) (run : WolfeMajorCycle o C y C' y' n) :
    C'=insert (o y) C ∧ y'=z ∧ n=1 := by
  obtain ⟨_,κ,hκ,hdec,p,w,B,u,hr,hp,_,_,_,_,_,hminor,hB,hy⟩ := run
  have hc' : IsCorralAt (maintainedSet p Finset.univ) z := by
    rwa [maintainedSet_univ,hr]
  obtain ⟨hBU,hn,hpoint⟩ := (minorCorrection_at_corral hp hc' w).2 B u n hminor
  refine ⟨?_,hy.symm.trans hpoint,hn⟩
  rw [← hB,hBU,maintainedSet_univ,hr]

end
end SPLP
