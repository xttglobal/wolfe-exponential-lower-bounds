/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ProjectionEmbedding

namespace SPLP.Embedding
noncomputable section
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Inserting a zero coefficient commutes with injective relabeling. -/
theorem weights_update_zero (e : ι → κ) (he : Function.Injective e) (w : ι → ℝ) (i : ι) :
    weights e (Function.update w i 0)=Function.update (weights e w) (e i) 0 := by
  classical
  funext j
  by_cases hj : ∃ a,e a=j
  · obtain ⟨a,rfl⟩ := hj
    simp only [weights_apply e he,Function.update_apply,he.eq_iff]
  · have hji : j≠e i := fun h => hj ⟨i,h.symm⟩
    rw [Function.update_of_ne hji]
    simp only [weights,Function.extend_apply' _ _ j hj]

end
end SPLP.Embedding
