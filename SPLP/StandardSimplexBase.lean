/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexBaseConverse

namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The literal rank-one set function used in the remark. -/
def standardSimplexFunction (S : Finset α) : ℝ := if S.Nonempty then 1 else 0

theorem standardSimplexFunction_eq :
    standardSimplexFunction (α := α) = positiveSimplexFunction 0 1 Finset.univ := by
  funext S
  simp [standardSimplexFunction, positiveSimplexFunction, hit]

theorem standardSimplex_submodular : IsSubmodular (standardSimplexFunction (α := α)) := by
  rw [standardSimplexFunction_eq]
  exact positiveSimplex_submodular 0 (by norm_num) Finset.univ

theorem standardSimplex_empty : standardSimplexFunction (∅ : Finset α) = 0 := by
  simp [standardSimplexFunction]

theorem standardSimplex_base [Nonempty α] :
    basePolytope (standardSimplexFunction (α := α)) =
      convexHull ℝ (Set.range (fun i : α =>
        (WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0) : EuclideanSpace ℝ α))) := by
  rw [standardSimplexFunction_eq, positiveSimplex_base 0 (by norm_num : (0 : ℝ) < 1)
    Finset.univ_nonempty]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by simp [RegularSimplex.translatedVertex]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, Finset.mem_univ _⟩, by simp [RegularSimplex.translatedVertex]⟩

end
end SPLP.Submodular
