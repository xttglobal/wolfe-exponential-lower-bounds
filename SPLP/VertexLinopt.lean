/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorMajor

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ] [Nonempty κ]

/-- A finite linear minimization oracle; its tie choice is unspecified. -/
def vertexLinopt (q : κ → E) (y : E) : E :=
  q (Classical.choose (Finset.exists_min_image Finset.univ (fun i => inner ℝ (q i) y) Finset.univ_nonempty))

theorem vertexLinopt_spec (q : κ → E) : IsVertexLinopt q (vertexLinopt q) := by
  intro y
  refine ⟨Set.mem_range_self _,?_⟩
  intro i
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun i => inner ℝ (q i) y) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

end
end SPLP
