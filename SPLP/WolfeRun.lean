/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeReindex

namespace SPLP
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Wolfe major cycle with arbitrary finite vertex labels. The oracle's
strictly improving vertex is adjoined with weight zero; all old weights are
positive. Correction uses the actual minor-cycle relation, not minimization
on the accumulated history hull. -/
def WolfeMajorCycle (oracle : E → E) (C : Set E) (y : E) (C' : Set E) (y' : E) (n : ℕ) : Prop :=
  inner ℝ (oracle y) y < ‖y‖ ^ 2 ∧
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : ι → E) (w : ι → ℝ)
      (B : Finset ι) (u : ι → ℝ),
    Set.range p = insert (oracle y) C ∧ AffineIndependent ℝ p ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ weightedPoint p Finset.univ w = y ∧
    (∀ i, p i = oracle y → w i = 0) ∧ (∀ i, p i ≠ oracle y → 0 < w i) ∧
    MinorCorrection p Finset.univ w B u n ∧ maintainedSet p B = C' ∧ weightedPoint p B u = y'

/-- A completed Wolfe run, with its actual stopping test. No duration or
reference-trajectory condition is built into this definition. -/
structure WolfeRun (oracle : E → E) (start : E) (N : ℕ) where
  point : ℕ → E
  corral : ℕ → Set E
  minorCount : ℕ → ℕ
  initial : point 0 = start
  initial_corral : corral 0 = {start}
  step : ∀ m < N, WolfeMajorCycle oracle (corral m) (point m)
    (corral (m + 1)) (point (m + 1)) (minorCount m)
  terminal : ‖point N‖ ^ 2 ≤ inner ℝ (oracle (point N)) (point N)

end
end SPLP
