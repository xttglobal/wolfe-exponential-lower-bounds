/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalCorrectionCertificate
import SPLP.CorralCertificateTransport

namespace SPLP.RationalCertificate
noncomputable section
variable {d ι : Type} [Fintype d] [Fintype ι] [DecidableEq ι]

/-- Rational stage evidence, interpreted in the existing real Wolfe model.
Independence is derived from the incoming corral and strict improvement. -/
theorem major {oracle : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {C : Set (EuclideanSpace ℝ d)} (p : ι → d → ℚ) (y enter : d → ℚ)
    (w u : ι → ℚ) (B : Finset ι) (n : ℕ)
    (hc : IsCorralAt C (vector y)) (hinj : Function.Injective p)
    (hrange : Set.range (fun i => vector (p i)) = insert (vector enter) C)
    (horacle : oracle (vector y) = vector enter)
    (himprove : dot enter y < dot y y)
    (hnonneg : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hpoint : point p Finset.univ w = y)
    (hzero : ∀ i, p i = enter → w i = 0)
    (hpositive : ∀ i, p i ≠ enter → 0 < w i)
    (trace : Correction p Finset.univ w B u n) :
    WolfeMajorCycle oracle C (vector y)
      (maintainedSet (fun i => vector (p i)) B) (vector (point p B u)) n ∧
    IsCorralAt (maintainedSet (fun i => vector (p i)) B) (vector (point p B u)) ∧
    ∀ C' y' n', WolfeMajorCycle oracle C (vector y) C' y' n' →
      C' = maintainedSet (fun i => vector (p i)) B ∧ y' = vector (point p B u) ∧ n' = n := by
  have himp : inner ℝ (vector enter) (vector y) < ‖vector y‖ ^ 2 := by
    rw [inner_vector, norm_sq_vector]
    exact_mod_cast himprove
  have hp := hc.enlarged_independent himp (fun i => vector (p i))
    (vector_injective.comp hinj) hrange
  have hr : Set.range (fun i => vector (p i)) = insert (oracle (vector y)) C := by
    rwa [horacle]
  have hw : weightedPoint (fun i => vector (p i)) Finset.univ (fun i => (w i : ℝ)) = vector y := by
    rw [weightedPoint_vector, hpoint]
  have h := finite_major_certificate (fun i => vector (p i)) hp
    (fun i => (w i : ℝ)) (fun i => (u i : ℝ)) B n (by rwa [horacle]) hr
    (fun i => by exact_mod_cast hnonneg i) (by exact_mod_cast hsum) hw
    (fun i hi => by
      rw [horacle] at hi
      exact_mod_cast hzero i (vector_injective hi))
    (fun i hi => by
      have hne : p i ≠ enter := fun he => hi (by rw [he, horacle])
      exact_mod_cast hpositive i hne) trace.real
  have hc' := trace.real.to_minor.output_corral hp
  rw [weightedPoint_vector] at h hc'
  exact ⟨h.1, hc', h.2⟩

end
end SPLP.RationalCertificate
