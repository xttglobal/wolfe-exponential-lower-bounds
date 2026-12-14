/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRunProjectionMeasurements
import SPLP.NNLSDescent

namespace SPLP
noncomputable section

variable {d : ℕ} {ι : Type} [DecidableEq ι]

/-- Warm iterates contribute coefficients and coordinates. The reference
minor loop does not test their squared norm. -/
def WarmObservation (p : ι → EuclideanSpace ℝ (Fin d)) (A : Finset ι)
    (w : ι → ℝ) (x : ℝ) : Prop :=
  (∃ i ∈ A, x = w i) ∨ ∃ r, x = weightedPoint p A w r

def ProjectionObservation (p : ι → EuclideanSpace ℝ (Fin d)) (A : Finset ι)
    (z : ι → ℝ) (x : ℝ) : Prop :=
  WarmObservation p A z x ∨ x = ‖weightedPoint p A z‖^2 ∨
    ∃ i ∈ A, x = inner ℝ (p i) (weightedPoint p A z)

def CorrectionObservation (p : ι → EuclideanSpace ℝ (Fin d)) (A : Finset ι)
    (w z : ι → ℝ) (θ x : ℝ) : Prop :=
  x = θ ∨ (∃ i ∈ A, z i ≤ 0 ∧ w i ≠ z i ∧ x = w i/(w i-z i)) ∨
    WarmObservation p A (mixWeights w z θ) x

/-- Scalars observed along a legal correction execution. Every projection,
ratio scan and warm update is tied to the actual constructor premises. -/
inductive MinorObservation (p : ι → EuclideanSpace ℝ (Fin d)) :
    Finset ι → (ι → ℝ) → Finset ι → (ι → ℝ) → ℕ → ℝ → Prop
  | warm {A w B u n x} (run : MinorCorrection p A w B u n)
      (value : WarmObservation p A w x) : MinorObservation p A w B u n x
  | accept {A w z x} (projection : AffineProjectionOn p A z)
      (positive : ∀ i ∈ A, 0 < z i) (value : ProjectionObservation p A z x) :
      MinorObservation p A w A z 1 x
  | delete {A w z θ D B u n x} (projection : AffineProjectionOn p A z)
      (nonpositive : ∃ i ∈ A, z i ≤ 0) (step : MaximalFeasibleStep A w z θ)
      (deletion : AllowedDeletion A (mixWeights w z θ) D)
      (next : MinorCorrection p (A \ D) (mixWeights w z θ) B u n)
      (value : ProjectionObservation p A z x ∨ CorrectionObservation p A w z θ x) :
      MinorObservation p A w B u (n+1) x
  | later {A w z θ D B u n x} (projection : AffineProjectionOn p A z)
      (nonpositive : ∃ i ∈ A, z i ≤ 0) (step : MaximalFeasibleStep A w z θ)
      (deletion : AllowedDeletion A (mixWeights w z θ) D)
      (next : MinorCorrection p (A \ D) (mixWeights w z θ) B u n)
      (value : MinorObservation p (A \ D) (mixWeights w z θ) B u n x) :
      MinorObservation p A w B u (n+1) x

theorem MinorObservation.run {p : ι → EuclideanSpace ℝ (Fin d)}
    {A B : Finset ι} {w u : ι → ℝ} {n : ℕ} {x : ℝ}
    (h : MinorObservation p A w B u n x) : MinorCorrection p A w B u n := by
  cases h with
  | warm run _ => exact run
  | accept hz hp _ => exact MinorCorrection.accept hz hp
  | delete hz hb hs hd hn _ => exact MinorCorrection.delete hz hb hs hd hn
  | later hz hb hs hd hn _ => exact MinorCorrection.delete hz hb hs hd hn

theorem MinorObservation.one {p : ι → EuclideanSpace ℝ (Fin d)}
    {A B : Finset ι} {w u : ι → ℝ} {x : ℝ}
    (h : MinorObservation p A w B u 1 x) :
    WarmObservation p A w x ∨ ProjectionObservation p B u x := by
  cases h with
  | warm _ hv => exact Or.inl hv
  | accept _ _ hv => exact Or.inr hv
  | delete _ _ _ _ hn _ => have h := hn.projection_count.1; omega
  | later _ _ _ _ hn _ => have h := hn.projection_count.1; omega

omit [DecidableEq ι] in
theorem WarmObservation.bound {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {w : ι → ℝ} {x : ℝ} {B : ℕ}
    (h : WarmObservation p A w x)
    (hw : ∀ i ∈ A, ScalarBitBound B (w i))
    (hy : ∀ r, ScalarBitBound B (weightedPoint p A w r)) : ScalarBitBound B x := by
  rcases h with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
  · exact hw i hi
  · exact hy r

omit [DecidableEq ι] in
theorem ProjectionObservation.bound {p : ι → EuclideanSpace ℝ (Fin d)}
    {A : Finset ι} {z : ι → ℝ} {x : ℝ} {B : ℕ}
    (h : ProjectionObservation p A z x) (hb : ProjectionMeasurementBound p A z B) :
    ScalarBitBound B x := by
  rcases h with hw | rfl | ⟨i,hi,rfl⟩
  · exact hw.bound hb.1 hb.2.1.1
  · exact hb.2.1.2
  · exact hb.2.2 i hi

theorem WarmObservation.before_deletion {p : ι → EuclideanSpace ℝ (Fin d)}
    {A D : Finset ι} {w : ι → ℝ} {x : ℝ}
    (h : WarmObservation p (A \ D) w x) (hd : AllowedDeletion A w D) :
    WarmObservation p A w x := by
  rcases h with ⟨i,hi,hx⟩ | ⟨r,hx⟩
  · exact Or.inl ⟨i,(Finset.mem_sdiff.mp hi).1,hx⟩
  · exact Or.inr ⟨r, by rwa [hd.weightedPoint_sdiff p] at hx⟩

end
end SPLP
