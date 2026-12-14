/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StrictCorrectionCertificate
import SPLP.WolfeFixedLabels

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- Finite correction evidence certifies an actual major cycle and forces
its physical output for every internal labeling and deletion convention. -/
theorem finite_major_certificate {oracle : E → E} {C : Set E} {y : E}
    (p : ι → E) (hp : AffineIndependent ℝ p) (w u : ι → ℝ) (B : Finset ι) (n : ℕ)
    (himprove : inner ℝ (oracle y) y < ‖y‖ ^ 2)
    (hrange : Set.range p = insert (oracle y) C)
    (hnonneg : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hpoint : weightedPoint p Finset.univ w = y)
    (hzero : ∀ i, p i = oracle y → w i = 0)
    (hpositive : ∀ i, p i ≠ oracle y → 0 < w i)
    (trace : StrictCorrectionCertificate p Finset.univ w B u n) :
    WolfeMajorCycle oracle C y (maintainedSet p B) (weightedPoint p B u) n ∧
    ∀ C' y' n', WolfeMajorCycle oracle C y C' y' n' →
      C' = maintainedSet p B ∧ y' = weightedPoint p B u ∧ n' = n := by
  constructor
  · exact ⟨himprove, ι, inferInstance, inferInstance, p, w, B, u,
      hrange, hp, hnonneg, hsum, hpoint, hzero, hpositive, trace.to_minor, rfl, rfl⟩
  · intro C' y' n' run
    obtain ⟨B', u', path, hlen, hpath, hC, hy⟩ := run.fixed_labels p hp Finset.univ w
      (by simpa only [maintainedSet_univ] using hrange) hsum hpoint
    obtain ⟨hB, hn, hu⟩ := trace.forces hp B' u' path.length hpath.to_minor
    subst B'
    refine ⟨hC.symm, ?_, hlen.symm.trans hn⟩
    rw [← hy]
    exact Finset.sum_congr rfl (fun i hi => congrArg (fun a : ℝ => a • p i) (hu i hi))

end
end SPLP
