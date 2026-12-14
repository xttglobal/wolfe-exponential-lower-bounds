/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalMajorCertificate
import SPLP.CounterRationalOracle
import SPLP.PairedCorral

namespace SPLP.RationalCertificate
noncomputable section
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

def realSet (V : Finset (d → ℚ)) : Set (EuclideanSpace ℝ d) := vector '' (↑V : Set (d → ℚ))

omit [DecidableEq d] [Fintype ι] [DecidableEq ι] in
theorem maintainedSet_realSet (p : ι → d → ℚ) (A : Finset ι) :
    maintainedSet (fun i => vector (p i)) A = realSet (A.image p) := by
  simp [maintainedSet, realSet, Finset.coe_image, Set.image_image]

omit [DecidableEq d] in
theorem initial_corral (y : d → ℚ) : IsCorralAt (realSet {y}) (vector y) := by
  have h := corral_of_positive_stationarity (fun _ : Unit => vector y)
    (affineIndependent_of_subsingleton ℝ _) (fun _ => (1 : ℝ))
    (fun _ => zero_lt_one) (by simp) (‖vector y‖ ^ 2)
    (fun _ => by simp)
  simpa [realSet] using h

/-- All range and adjacency checks for a numerical stage are finite rational
set equalities; the Euclidean set transport is proved once here. -/
theorem stage {oracle : EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    (p : ι → d → ℚ) (V V' : Finset (d → ℚ)) (y y' enter : d → ℚ)
    (w u : ι → ℚ) (B : Finset ι) (n : ℕ)
    (hc : IsCorralAt (realSet V) (vector y)) (hinj : Function.Injective p)
    (hbefore : Finset.univ.image p = insert enter V) (hafter : B.image p = V')
    (horacle : oracle (vector y) = vector enter) (himprove : dot enter y < dot y y)
    (hnonneg : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hpoint : point p Finset.univ w = y) (hpoint' : point p B u = y')
    (hzero : ∀ i, p i = enter → w i = 0)
    (hpositive : ∀ i, p i ≠ enter → 0 < w i)
    (trace : Correction p Finset.univ w B u n) :
    WolfeMajorCycle oracle (realSet V) (vector y) (realSet V') (vector y') n ∧
    IsCorralAt (realSet V') (vector y') ∧
    ∀ C' z' n', WolfeMajorCycle oracle (realSet V) (vector y) C' z' n' →
      C' = realSet V' ∧ z' = vector y' ∧ n' = n := by
  have hr : Set.range (fun i => vector (p i)) = insert (vector enter) (realSet V) := by
    rw [← maintainedSet_univ, maintainedSet_realSet, hbefore]
    simp [realSet, Set.image_insert_eq]
  have h := major p y enter w u B n hc hinj hr horacle himprove hnonneg hsum hpoint
    hzero hpositive trace
  simpa only [maintainedSet_realSet, hafter, hpoint'] using h

end
end SPLP.RationalCertificate
