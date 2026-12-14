/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ResetDeletion

namespace SPLP.Simplex.Reset
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The first boundary is an actual maximal feasible step, not merely the
only possible value of a step assumed to exist. -/
theorem first_boundary_maximal (u : ι → ℝ) (hu : ∀ i,0<u i) {t β γ : ℝ}
    (ht : 0<t ∧ t<1) (hβ : β<0) (hγ : 0<γ) (hs : 0<1-β-γ) :
    MaximalFeasibleStep Finset.univ (resetWeights u (1-t) t) (resetWeights u β γ)
      (boundaryFraction t β) := by
  have hf := boundaryFraction_bounds ht.2 hβ
  have hc := first_boundary_coefficients u ht hβ hγ hs
  refine ⟨hf.1.le,hf.2.le,?_,?_⟩
  · rintro (_ | (_ | i)) _
    · exact hc.2.2.le
    · exact hc.2.1.le
    · exact (hc.1 i).ge
  · intro θ _ _ hfeasible
    let i : ι := Classical.choice inferInstance
    have hn := hfeasible (some (some i)) (Finset.mem_univ _)
    dsimp only [mixWeights,resetWeights] at hn
    have hprod : 0≤((1-θ)*(1-t)+θ*β)*u i := by nlinarith only [hn]
    have hcoef := nonneg_of_mul_nonneg_left hprod (hu i)
    have hd : 0<1-t-β := by linarith [ht.2]
    unfold boundaryFraction
    rw [le_div_iff₀ hd]
    nlinarith only [hcoef]

end
end SPLP.Simplex.Reset
