/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCorralValidity

namespace SPLP
noncomputable section

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq ι]

def weightedPoint (p : ι → E) (A : Finset ι) (w : ι → ℝ) : E := ∑ i ∈ A, w i • p i

def maintainedSet (p : ι → E) (A : Finset ι) : Set E := p '' (↑A : Set ι)

/-- An affine projection is specified by the actual optimization problem.
No positivity is required of its barycentric coefficients. -/
def AffineProjectionOn (p : ι → E) (A : Finset ι) (z : ι → ℝ) : Prop :=
  (∑ i ∈ A, z i = 1) ∧ ∀ v ∈ affineSpan ℝ (maintainedSet p A), ‖weightedPoint p A z‖ ≤ ‖v‖

def mixWeights (w z : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => (1 - t) * w i + t * z i

def MaximalFeasibleStep (A : Finset ι) (w z : ι → ℝ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ (∀ i ∈ A, 0 ≤ mixWeights w z θ i) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ i ∈ A, 0 ≤ mixWeights w z t i) → t ≤ θ

/-- Exactly the manuscript's two deletion conventions: delete one zero
coefficient, or delete all zero coefficients. -/
def AllowedDeletion (A : Finset ι) (w : ι → ℝ) (D : Finset ι) : Prop :=
  D.Nonempty ∧ D ⊆ A.filter (fun i => w i = 0) ∧
    (D.card = 1 ∨ D = A.filter (fun i => w i = 0))

/-- Wolfe's affine-correction loop. Each constructor counts one projection.
A positive projection is accepted; otherwise the maximal feasible segment is
followed, allowed zeros are deleted, and projection is repeated. -/
inductive MinorCorrection (p : ι → E) : Finset ι → (ι → ℝ) → Finset ι → (ι → ℝ) → ℕ → Prop
  | accept {A w z} (projection : AffineProjectionOn p A z) (positive : ∀ i ∈ A, 0 < z i) :
      MinorCorrection p A w A z 1
  | delete {A w z θ D B u n} (projection : AffineProjectionOn p A z)
      (nonpositive : ∃ i ∈ A, z i ≤ 0) (step : MaximalFeasibleStep A w z θ)
      (deletion : AllowedDeletion A (mixWeights w z θ) D)
      (next : MinorCorrection p (A \ D) (mixWeights w z θ) B u n) :
      MinorCorrection p A w B u (n + 1)

omit [DecidableEq ι] in
theorem weightedPoint_mem_affineSpan {p : ι → E} {A : Finset ι} {w : ι → ℝ}
    (hw : ∑ i ∈ A, w i = 1) : weightedPoint p A w ∈ affineSpan ℝ (maintainedSet p A) := by
  have h := affineCombination_mem_affineSpan_image hw (s' := (↑A : Set ι))
    (fun i hi hn => (hn hi).elim) p
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h

omit [DecidableEq ι] in
theorem projection_eq_at_unique_minimum {p : ι → E} {A : Finset ι} {z : ι → ℝ} {y : E}
    (hz : AffineProjectionOn p A z) (hy : y ∈ affineSpan ℝ (maintainedSet p A))
    (hu : ∀ v ∈ affineSpan ℝ (maintainedSet p A), ‖v‖ ≤ ‖y‖ → v = y) :
    weightedPoint p A z = y :=
  hu _ (weightedPoint_mem_affineSpan hz.1) (hz.2 y hy)

omit [DecidableEq ι] in
theorem projection_weights_eq {p : ι → E} (hp : AffineIndependent ℝ p)
    {A : Finset ι} {z z₀ : ι → ℝ} (hz : AffineProjectionOn p A z)
    (hs : ∑ i ∈ A, z₀ i = 1)
    (hu : ∀ v ∈ affineSpan ℝ (maintainedSet p A),
      ‖v‖ ≤ ‖weightedPoint p A z₀‖ → v = weightedPoint p A z₀) :
    ∀ i ∈ A, z i = z₀ i := by
  have heq := projection_eq_at_unique_minimum hz (weightedPoint_mem_affineSpan hs) hu
  exact hp.eq_of_sum_eq_sum (hz.1.trans hs.symm) heq

/-- On a corral every legal correction execution accepts the first projection.
The conclusion covers arbitrary projection choices and deletion conventions. -/
theorem minorCorrection_forced_accept {p : ι → E} (hp : AffineIndependent ℝ p)
    {A B : Finset ι} {w z₀ u : ι → ℝ} {n : ℕ}
    (hs : ∑ i ∈ A, z₀ i = 1) (hpos : ∀ i ∈ A, 0 < z₀ i)
    (hu : ∀ v ∈ affineSpan ℝ (maintainedSet p A),
      ‖v‖ ≤ ‖weightedPoint p A z₀‖ → v = weightedPoint p A z₀)
    (run : MinorCorrection p A w B u n) :
    B = A ∧ n = 1 ∧ ∀ i ∈ A, u i = z₀ i := by
  cases run with
  | accept hz _ => exact ⟨rfl, rfl, projection_weights_eq hp hz hs hu⟩
  | delete hz hbad _ _ _ =>
    obtain ⟨i, hi, hzi⟩ := hbad
    have heq := projection_weights_eq hp hz hs hu i hi
    have := hpos i hi
    linarith

/-- Reindex a corral's positive barycentric witness on any injective finite
listing of exactly its vertices. This transports the actual optimizer and
does not posit new coefficient or stationarity hypotheses. -/
theorem IsCorralAt.reindex {p : ι → E} (hp : Function.Injective p) {A : Finset ι} {y : E}
    (hc : IsCorralAt (maintainedSet p A) y) :
    ∃ z : ι → ℝ, (∀ i ∈ A, 0 < z i) ∧ (∑ i ∈ A, z i = 1) ∧
      weightedPoint p A z = y ∧ AffineProjectionOn p A z ∧
      (∀ v ∈ affineSpan ℝ (maintainedSet p A), ‖v‖ ≤ ‖y‖ → v = y) := by
  classical
  obtain ⟨κ, hκ, q, a, hrange, hq, ha, hsum, hpoint, hmem, hmin, huniq⟩ := hc
  let pA : A → E := fun i => p i.val
  have hpA : Function.Injective pA := hp.comp Subtype.val_injective
  have hr : Set.range pA = Set.range q := by
    rw [hrange]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  let e : A ≃ κ := (Equiv.ofInjective pA hpA).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective q hq.injective).symm)
  have he (i : A) : q (e i) = p i.val := by
    exact Equiv.apply_ofInjective_symm hq.injective _
  let z : ι → ℝ := fun i => if hi : i ∈ A then a (e ⟨i, hi⟩) else 0
  have hz (i : A) : z i.val = a (e i) := by simp [z]
  have hzsum : (∑ i ∈ A, z i) = 1 := by
    rw [← Finset.sum_attach]
    simp only [Finset.attach_eq_univ, hz]
    rw [e.sum_comp]
    exact hsum
  have hzpoint : weightedPoint p A z = y := by
    unfold weightedPoint
    rw [← Finset.sum_attach]
    simp only [Finset.attach_eq_univ, hz, ← he]
    rw [e.sum_comp (fun i => a i • q i)]
    exact hpoint
  refine ⟨z, ?_, hzsum, hzpoint, ⟨hzsum, ?_⟩, huniq⟩
  · intro i hi
    simpa only [hz ⟨i, hi⟩] using ha (e ⟨i, hi⟩)
  · rw [hzpoint]
    exact hmin

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] in
@[simp] theorem maintainedSet_univ [Fintype ι] (p : ι → E) : maintainedSet p Finset.univ = Set.range p := by
  simp [maintainedSet]

/-- A corral has a legal one-projection execution, and every legal execution
has that same length, maintained set and output point. -/
theorem minorCorrection_at_corral {p : ι → E} (hp : AffineIndependent ℝ p)
    {A : Finset ι} {y : E} (hc : IsCorralAt (maintainedSet p A) y) (w : ι → ℝ) :
    (∃ z, MinorCorrection p A w A z 1 ∧ weightedPoint p A z = y) ∧
    (∀ B u n, MinorCorrection p A w B u n → B = A ∧ n = 1 ∧ weightedPoint p B u = y) := by
  obtain ⟨z, hpos, hsum, hpoint, hproj, hu⟩ := hc.reindex hp.injective
  refine ⟨⟨z, MinorCorrection.accept hproj hpos, hpoint⟩, ?_⟩
  intro B u n run
  have hu' : ∀ v ∈ affineSpan ℝ (maintainedSet p A),
      ‖v‖ ≤ ‖weightedPoint p A z‖ → v = weightedPoint p A z := by simpa [hpoint] using hu
  obtain ⟨rfl, hn, hw⟩ := minorCorrection_forced_accept hp hsum hpos hu' run
  refine ⟨rfl, hn, ?_⟩
  rw [← hpoint]
  exact Finset.sum_congr rfl (fun i hi => congrArg (fun a : ℝ => a • p i) (hw i hi))

omit [DecidableEq ι] in
theorem MaximalFeasibleStep.unique {A : Finset ι} {w z z' : ι → ℝ} {θ θ' : ℝ}
    (h : MaximalFeasibleStep A w z θ) (h' : MaximalFeasibleStep A w z' θ')
    (heq : ∀ i ∈ A, z i = z' i) : θ = θ' := by
  apply le_antisymm
  · apply h'.2.2.2 θ h.1 h.2.1
    intro i hi
    simpa only [mixWeights, heq i hi] using h.2.2.1 i hi
  · apply h.2.2.2 θ' h'.1 h'.2.1
    intro i hi
    simpa only [mixWeights, heq i hi] using h'.2.2.1 i hi

omit [DecidableEq ι] in
theorem AllowedDeletion.unique_zero {A D : Finset ι} {w : ι → ℝ} {a : ι}
    (hD : AllowedDeletion A w D) (hz : ∀ i ∈ A, w i = 0 ↔ i = a) : D = {a} := by
  have hsub : D ⊆ {a} := by
    intro i hi
    obtain ⟨hiA, hwi⟩ := Finset.mem_filter.mp (hD.2.1 hi)
    exact Finset.mem_singleton.mpr ((hz i hiA).mp hwi)
  apply Finset.Subset.antisymm hsub
  obtain ⟨i, hi⟩ := hD.1
  have heq := Finset.mem_singleton.mp (hsub hi)
  subst i
  exact Finset.singleton_subset_iff.mpr hi

/-- The correction loop's strict termination measure. -/
theorem AllowedDeletion.card_drop {A D : Finset ι} {w : ι → ℝ}
    (hD : AllowedDeletion A w D) : (A \ D).card < A.card := by
  have hsub : D ⊆ A := hD.2.1.trans (Finset.filter_subset _ _)
  have heq := Finset.card_sdiff_add_card_eq_card hsub
  have hpos := Finset.card_pos.mpr hD.1
  omega

/-- Every correction execution makes at least one projection and at most
as many projections as there were vertices before correction. Every
nonaccepting step strictly decreases the finite termination measure. -/
theorem MinorCorrection.projection_count {p : ι → E} {A B : Finset ι}
    {w u : ι → ℝ} {n : ℕ} (run : MinorCorrection p A w B u n) : 1 ≤ n ∧ n ≤ A.card := by
  induction run with
  | @accept A w z hz _ =>
    have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1]; norm_num)
    exact ⟨le_rfl, Finset.card_pos.mpr hA⟩
  | delete _ _ _ hD _ ih =>
    have hdrop := hD.card_drop
    omega


theorem MinorCorrection.output_projection {p : ι → E} {A B : Finset ι}
    {w u : ι → ℝ} {n : ℕ} (run : MinorCorrection p A w B u n) :
    AffineProjectionOn p B u ∧ ∀ i ∈ B, 0 < u i := by
  induction run with
  | accept hz hp => exact ⟨hz, hp⟩
  | delete _ _ _ _ _ ih => exact ih

end
end SPLP
