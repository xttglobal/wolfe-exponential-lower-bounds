/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterWarmBitBounds
import SPLP.CounterAcceptedTerminalBounds
import SPLP.CounterProjectionBitBounds
import SPLP.CounterRatioWitness
import SPLP.CounterRun

namespace SPLP
open RatioCertificate
noncomputable section

/-- Reduced numerator/denominator lengths, as in the exact counter experiment. -/
def ScalarBitBound (B : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℚ, (z : ℝ) = x ∧ componentBits z ≤ B

theorem ScalarBitBound.mono {B C : ℕ} {x : ℝ} (h : ScalarBitBound B x) (hBC : B ≤ C) :
    ScalarBitBound C x := by
  obtain ⟨z,hz,hb⟩ := h
  exact ⟨z,hz,hb.trans hBC⟩

theorem ScalarBitBound.zero {B : ℕ} (hB : 1 ≤ B) : ScalarBitBound B 0 := by
  refine ⟨0, by simp, ?_⟩
  have hz : componentBits (0 : ℚ) = 1 := by norm_num [componentBits]; decide
  rwa [hz]

/-- Barycentric properties transfer to arbitrary maintained labels. Values
outside the maintained finite set are deliberately not constrained. -/
theorem barycentric_property_on {E ι κ : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] {p : ι → E} {A : Finset ι}
    {q : κ → E} {w : ι → ℝ} {z : κ → ℝ} (hp : AffineIndependent ℝ p)
    (hq : AffineIndependent ℝ q) (hr : maintainedSet p A = Set.range q)
    (hw : ∑ i ∈ A, w i = 1) (hz : ∑ j, z j = 1)
    (hpoint : weightedPoint p A w = ∑ j, z j • q j)
    {P : ℝ → Prop} (hP : ∀ j, P (z j)) : ∀ i ∈ A, P (w i) := by
  classical
  let pA : A → E := fun i => p i.val
  have hpA : AffineIndependent ℝ pA := hp.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  have hrA : Set.range pA = Set.range q := by
    rw [← hr]
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hwA : (∑ i : A, w i.val) = 1 := by
    simpa only [Finset.sum_coe_sort] using hw
  have hpointA : (∑ i : A, w i.val • pA i) = ∑ j, z j • q j := by
    change (∑ i : A, w i.val • p i.val) = _
    rw [Finset.sum_coe_sort A (fun i => w i • p i)]
    exact hpoint
  obtain ⟨e,_,he⟩ := barycentric_reindex_unique hpA hq hrA hwA hz hpointA
  intro i hi
  rw [show w i = z (e ⟨i,hi⟩) from he ⟨i,hi⟩]
  exact hP _

def PointMeasurementBound {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (B : ℕ) : Prop :=
  (∀ r, ScalarBitBound B (y r)) ∧ ScalarBitBound B (‖y‖^2)

def ProjectionMeasurementBound {d : ℕ} {ι : Type}
    (p : ι → EuclideanSpace ℝ (Fin d)) (A : Finset ι) (z : ι → ℝ) (B : ℕ) : Prop :=
  (∀ i ∈ A, ScalarBitBound B (z i)) ∧
  PointMeasurementBound (weightedPoint p A z) B ∧
  (∀ i ∈ A, ScalarBitBound B (inner ℝ (p i) (weightedPoint p A z)))

end
end SPLP
