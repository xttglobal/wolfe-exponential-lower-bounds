/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCounterPoints

namespace SPLP.Star
noncomputable section
open Counter

/-- All positive box corral representations with the starting margin become
actual star corrals, including the affine-minimum and uniqueness conditions. -/
theorem transformed_corral {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ ι) (hp : AffineIndependent ℝ p) (a : κ) (ha : p a = ones)
    (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {y : EuclideanSpace ℝ ι} (hcomb : ∑ i, w i • p i = y)
    (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖)
    (hmargin : ‖y‖ ^ 2 < (Fintype.card ι + 1) * w a) :
    IsCorralAt (embedding '' Set.range p) (embedding (transformedPoint y)) := by
  have hy : y ∈ affineSpan ℝ (Set.range p) := by
    rw [← hcomb]
    simpa only [weightedPoint, maintainedSet_univ] using weightedPoint_mem_affineSpan (p := p) (A := Finset.univ) hs
  have hu : (ones : EuclideanSpace ℝ ι) ∈ affineSpan ℝ (Set.range p) := by
    rw [← ha]
    exact mem_affineSpan ℝ (Set.mem_range_self a)
  have hη := (projection_data _ hu hy hmin).2.1
  have ht := transformed_affine_minimum _ hu hy hmin
  have hspace : (affineSpan ℝ (Set.range p)).map embedding.toAffineMap =
      affineSpan ℝ (embedding '' Set.range p) := by
    rw [AffineSubspace.map_span]
    rfl
  rw [hspace] at ht
  refine ⟨κ, inferInstance, embedding ∘ p, transformedWeights y a w, Set.range_comp _ _,
    hp.map' embedding.toAffineMap embedding_injective, ?_, transformedWeights_sum y a w hs, ?_, ht⟩
  · intro i
    by_cases hi : i = a
    · subst i
      exact (transformedWeights_start_positive hη a w).mpr hmargin
    · exact (transformedWeights_away_positive hη a w hi).mpr (hw i)
  · simpa only [map_sum, map_smul, Function.comp_apply] using
      congrArg embedding (transformedWeights_combination y a w p ha hcomb)

theorem counter_corral {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    IsCorralAt (corral c b m) (point c b m) := by
  by_cases hterm : m = 2 ^ b
  · subst m
    have h := transformed_corral (Counter.terminalVertices c b) (Counter.terminal_affineIndependent hc b)
      none (start_eq_ones c b) (terminalWeights c b) (terminalWeights_pos hc b)
      (terminalWeights_sum c b) (terminalWeights_combination hc b)
      (by simp) (by
        have hpos := terminalWeights_pos hc b none
        simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_pos (by positivity) hpos)
    simpa only [corral, point, corralSet, closedPoint_terminal, Counter.terminalCorral_range] using h
  · have hm' : m < 2 ^ b := by omega
    have h := transformed_corral (activeCorralVertices c b m) (activeCorral_affineIndependent (by linarith) b m)
      none (start_eq_ones c b) (activeWeights c b m) (activeWeights_pos hc hm')
      (activeWeights_sum c hm') (activeWeights_combination hc hm')
      (closedPoint_affine_minimum hc hm').2.1 (by
        simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc,
          (show (1 : ℝ) + 1 = 2 by norm_num)] using (corral_margin hc hm').2)
    simpa only [corral, point, corralSet, activeCorral_range c hm'] using h

end
end SPLP.Star
