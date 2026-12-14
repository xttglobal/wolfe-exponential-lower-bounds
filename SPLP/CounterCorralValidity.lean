/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTrajectory
import SPLP.CounterCoefficientFormulas

namespace SPLP

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The manuscript's definition of a corral: a finite affinely independent
family whose unique affine minimum has strictly positive barycentric weights.
The range equality ties the indexed witness to the specified set of vertices. -/
def IsCorralAt (C : Set E) (y : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → E) (w : ι → ℝ),
    Set.range p = C ∧ AffineIndependent ℝ p ∧
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = y) ∧
    y ∈ affineSpan ℝ C ∧
    (∀ v ∈ affineSpan ℝ C, ‖y‖ ≤ ‖v‖) ∧
    (∀ v ∈ affineSpan ℝ C, ‖v‖ ≤ ‖y‖ → v = y)

namespace Counter
noncomputable section

/-- Lemma `lem:cpcorral`, including the terminal corral and κ>0
at every nonterminal counter state. -/
theorem counter_corral {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    IsCorralAt (corralSet c b m) (closedPoint c b m) ∧
    (m < 2 ^ b → 0 < kappa c (prefixLength b m) (bitSet b m)) := by
  constructor
  · rcases lt_or_eq_of_le hm with hlt | rfl
    · refine ⟨Option {j : Fin (b + 1) // j ∈ corralIndices b m}, inferInstance,
        activeCorralVertices c b m, activeWeights c b m, activeCorral_range c hlt,
        activeCorral_affineIndependent (by linarith) b m, activeWeights_pos hc hlt,
        activeWeights_sum c hlt, activeWeights_combination hc hlt, ?_⟩
      simpa only [corralSet, ← activeCorral_range c hlt] using closedPoint_affine_minimum hc hlt
    · refine ⟨Option (Fin (b + 1)), inferInstance, terminalVertices c b, terminalWeights c b,
        terminalCorral_range c b, terminal_affineIndependent hc b, terminalWeights_pos hc b,
        terminalWeights_sum c b, ?_, ?_, ?_, ?_⟩
      · simpa using terminalWeights_combination hc b
      · exact convexHull_subset_affineSpan _ (closedPoint_mem_corralSet hc le_rfl)
      · simp
      · intro v _ hv
        simpa using norm_eq_zero.mp (le_antisymm (by simpa using hv) (norm_nonneg v))
  · intro hlt
    exact (kappa_bounds hc (prefixLength_bounds hlt).1 (bitSet b m) (bitSet_after_prefix hlt)).1

end
end Counter
end SPLP
