/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWolfeTheorem

namespace SPLP
noncomputable section

theorem nnlsSlice_eq_at {α : Type} (f g : ℕ → α) (s n : ℕ)
    (he : nnlsSlice f s n = nnlsSlice g s n) (t : ℕ) (hlo : s ≤ t) (hhi : t < s+n) : f t = g t := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have hh := List.cons.inj he
    by_cases ht : t=s
    · subst t; exact hh.1
    · exact ih (s+1) hh.2 (by omega) (by omega)

namespace Simplex

/-- All completed iterates agree across arbitrary linopt tie policies
and arbitrary permitted minor-deletion choices, not just their counts. -/
theorem wolfe_policy_independent (k : ℕ)
    {oracle₁ oracle₂ : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho₁ : IsVertexLinopt (wolfeVertices k) oracle₁) (ho₂ : IsVertexLinopt (wolfeVertices k) oracle₂)
    {N₁ N₂ : ℕ} (run₁ : WolfeRun oracle₁ (wolfeVertices k none) N₁)
    (run₂ : WolfeRun oracle₂ (wolfeVertices k none) N₂) :
    N₁ = N₂ ∧ ∀ m ≤ N₁, run₁.corral m = run₂.corral m ∧ run₁.point m = run₂.point m := by
  have hN : N₂ = N₁ := (wolfe_major_count k ho₂ run₂).trans (wolfe_major_count k ho₁ run₁).symm
  subst N₂
  refine ⟨rfl,?_⟩
  obtain ⟨nnls₁,hpoint₁,hcorral₁,_⟩ := anchor_run_pullback k ho₁ run₁
  obtain ⟨nnls₂,hpoint₂,hcorral₂,_⟩ := anchor_run_pullback k ho₂ run₂
  have hl : nnlsSlice nnls₁.support 1 N₁ = nnlsSlice nnls₂.support 1 N₁ :=
    (nnls_run_supports_exact k nnls₁).trans (nnls_run_supports_exact k nnls₂).symm
  intro m hm
  have hA : nnls₁.support m = nnls₂.support m := by
    by_cases hz : m=0
    · subst m; rw [nnls₁.initial_support,nnls₂.initial_support]
    · exact nnlsSlice_eq_at _ _ 1 N₁ hl m (by omega) (by omega)
  refine ⟨by rw [hcorral₁ m hm,hcorral₂ m hm,hA],?_⟩
  have hp₁ := Anchor.projection_forward (anchorRadius_pos k).ne' (Anchor.nnls_completed nnls₁ m hm).1
  have hp₂ := Anchor.projection_forward (anchorRadius_pos k).ne' (Anchor.nnls_completed nnls₂ m hm).1
  rw [hA] at hp₁
  have hh := projection_eq_at_unique_minimum hp₁ (weightedPoint_mem_affineSpan hp₂.1)
    (hp₂.unique_point _)
  rw [Anchor.weightedPoint_eq _ _ (anchorRadius_pos k).ne',
    Anchor.weightedPoint_eq _ _ (anchorRadius_pos k).ne'] at hh
  rw [hpoint₁ m hm,hpoint₂ m hm,hA]
  exact hh

end Simplex
end
end SPLP
