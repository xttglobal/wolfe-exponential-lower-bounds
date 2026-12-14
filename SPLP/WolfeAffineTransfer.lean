/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRun

/-! Exact transport of Wolfe's algorithm under affine maps for which the
inner product is multiplied by a positive constant and translated by a fixed
constant. This is the invariant used in the two-element block reduction. -/

namespace SPLP
noncomputable section

variable {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure AffineNormTransfer (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  map : E →ᵃ[ℝ] F
  scale : ℝ
  offset : ℝ
  scale_pos : 0 < scale
  inner_eq : ∀ x y, inner ℝ (map x) (map y) = scale * inner ℝ x y + offset

namespace AffineNormTransfer
variable (T : AffineNormTransfer E F)

theorem norm_sq (x : E) : ‖T.map x‖ ^ 2 = T.scale * ‖x‖ ^ 2 + T.offset := by
  simpa only [real_inner_self_eq_norm_sq] using T.inner_eq x x

theorem norm_le_iff (x y : E) : ‖T.map x‖ ≤ ‖T.map y‖ ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), T.norm_sq, T.norm_sq,
    add_le_add_iff_right, mul_le_mul_iff_right₀ T.scale_pos,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem improving_iff (v y : E) :
    inner ℝ (T.map v) (T.map y) < ‖T.map y‖ ^ 2 ↔ inner ℝ v y < ‖y‖ ^ 2 := by
  rw [T.inner_eq, T.norm_sq, add_lt_add_iff_right, mul_lt_mul_iff_right₀ T.scale_pos]

theorem injective : Function.Injective T.map := by
  intro x y h
  have hxx : inner ℝ x x = inner ℝ x y := by
    apply mul_left_cancel₀ T.scale_pos.ne'
    have h1 := T.inner_eq x x
    have h2 := T.inner_eq x y
    rw [h] at h1 h2
    linarith
  have hyy : inner ℝ y y = inner ℝ x y := by
    apply mul_left_cancel₀ T.scale_pos.ne'
    have h1 := T.inner_eq y y
    have h2 := T.inner_eq x y
    rw [h] at h2
    linarith
  have hd := norm_sub_sq_real x y
  rw [real_inner_self_eq_norm_sq] at hxx hyy
  have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem weightedPoint (p : ι → E) (A : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ A, w i = 1) :
    SPLP.weightedPoint (T.map ∘ p) A w = T.map (SPLP.weightedPoint p A w) := by
  simpa only [SPLP.weightedPoint, Finset.affineCombination_eq_linear_combination _ _ _ hw] using
    (A.map_affineCombination p w hw T.map).symm

theorem maintainedSet (p : ι → E) (A : Finset ι) :
    SPLP.maintainedSet (T.map ∘ p) A = T.map '' SPLP.maintainedSet p A := by
  exact Set.image_comp _ _ _

theorem projection_iff (p : ι → E) (A : Finset ι) (z : ι → ℝ) :
    AffineProjectionOn (T.map ∘ p) A z ↔ AffineProjectionOn p A z := by
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, ?_⟩
    intro v hv
    apply (T.norm_le_iff _ _).mp
    rw [← T.weightedPoint p A z hs]
    apply hmin
    rw [T.maintainedSet, ← AffineSubspace.map_span]
    exact AffineSubspace.mem_map.mpr ⟨v, hv, rfl⟩
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, ?_⟩
    intro v hv
    rw [T.maintainedSet, ← AffineSubspace.map_span] at hv
    obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hv
    rw [T.weightedPoint p A z hs]
    exact (T.norm_le_iff _ _).mpr (hmin x hx)

/-- Coefficients, ratio steps, deletion sets, and the projection count are
literally unchanged under the affine transfer, in both directions. -/
theorem minorCorrection_iff [DecidableEq ι] (p : ι → E) (A B : Finset ι)
    (w u : ι → ℝ) (n : ℕ) :
    MinorCorrection (T.map ∘ p) A w B u n ↔ MinorCorrection p A w B u n := by
  constructor
  · intro h
    induction h with
    | accept hp hpos => exact .accept ((T.projection_iff _ _ _).mp hp) hpos
    | delete hp hbad hstep hdel hnext ih =>
      exact .delete ((T.projection_iff _ _ _).mp hp) hbad hstep hdel ih
  · intro h
    induction h with
    | accept hp hpos => exact .accept ((T.projection_iff _ _ _).mpr hp) hpos
    | delete hp hbad hstep hdel hnext ih =>
      exact .delete ((T.projection_iff _ _ _).mpr hp) hbad hstep hdel ih

/-- A legal major cycle transports with identical coefficients and minor count. -/
theorem majorCycle_map {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {C C' : Set E} {y y' : E} {n : ℕ}
    (run : WolfeMajorCycle oracle C y C' y' n) :
    WolfeMajorCycle oracle' (T.map '' C) (T.map y) (T.map '' C') (T.map y') n := by
  obtain ⟨himp, ι, hι, hdec, p, w, B, u, hr, hp, hnonneg, hs, hw, hzero,
    hpos, hminor, hC, hy⟩ := run
  refine ⟨?_, ι, hι, hdec, T.map ∘ p, w, B, u, ?_, hp.map' T.map T.injective,
    hnonneg, hs, ?_, ?_, ?_, (T.minorCorrection_iff p _ _ _ _ _).mpr hminor, ?_, ?_⟩
  · rw [horacle]
    exact (T.improving_iff _ _).mpr himp
  · rw [Set.range_comp, hr, Set.image_insert_eq, horacle]
  · rw [T.weightedPoint p _ w hs, hw]
  · intro i hi
    apply hzero i
    apply T.injective
    simpa only [Function.comp_apply, horacle] using hi
  · intro i hi
    apply hpos i
    intro heq
    apply hi
    simp only [Function.comp_apply, heq, horacle]
  · rw [T.maintainedSet, hC]
  · rw [T.weightedPoint p B u hminor.output_projection.1.1, hy]

/-- Pull back any legal major cycle starting in the image. The output is
proved to remain in that image; this is not assumed of an arbitrary run. -/
theorem majorCycle_pullback {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {C : Set E} {y : E} {C' : Set F} {y' : F} {n : ℕ}
    (run : WolfeMajorCycle oracle' (T.map '' C) (T.map y) C' y' n) :
    ∃ D z, WolfeMajorCycle oracle C y D z n ∧ C' = T.map '' D ∧ y' = T.map z := by
  classical
  obtain ⟨himp, ι, hι, hdec, p, w, B, u, hr, hp, hnonneg, hs, hw, hzero,
    hpos, hminor, hC, hy⟩ := run
  have hpre : ∀ i, ∃ x, T.map x = p i := by
    intro i
    have hi : p i ∈ Set.range p := Set.mem_range_self i
    rw [hr, horacle, ← Set.image_insert_eq] at hi
    obtain ⟨x, _, hx⟩ := hi
    exact ⟨x, hx⟩
  choose q hq using hpre
  have heq : T.map ∘ q = p := funext hq
  have hqrange : Set.range q = insert (oracle y) C := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi : p i ∈ Set.range p := Set.mem_range_self i
      rw [hr, horacle, ← Set.image_insert_eq, ← hq i] at hi
      obtain ⟨z, hz, hzx⟩ := hi
      exact T.injective hzx ▸ hz
    · intro hx
      have hx' : T.map x ∈ Set.range p := by
        rw [hr, horacle, ← Set.image_insert_eq]
        exact Set.mem_image_of_mem _ hx
      obtain ⟨i, hi⟩ := hx'
      exact ⟨i, T.injective ((hq i).trans hi)⟩
  have hminor' : MinorCorrection q Finset.univ w B u n := by
    apply (T.minorCorrection_iff q _ _ _ _ _).mp
    rwa [heq]
  refine ⟨SPLP.maintainedSet q B, SPLP.weightedPoint q B u,
    ⟨?_, ι, hι, hdec, q, w, B, u, hqrange, ?_, hnonneg, hs, ?_, ?_, ?_,
      hminor', rfl, rfl⟩, ?_, ?_⟩
  · apply (T.improving_iff _ _).mp
    rwa [horacle] at himp
  · apply AffineIndependent.of_comp T.map
    rwa [heq]
  · apply T.injective
    rw [← T.weightedPoint q _ w hs, heq]
    exact hw
  · intro i hi
    apply hzero i
    rw [← hq i, hi, horacle]
  · intro i hi
    apply hpos i
    intro he
    apply hi
    apply T.injective
    rw [hq, he, horacle]
  · rw [← hC, ← heq, T.maintainedSet]
  · rw [← hy, ← heq, T.weightedPoint q B u hminor'.output_projection.1.1]

/-- The image of a complete legal execution is a complete legal execution
of the same duration, with the same exact projection counts. -/
def mapRun {oracle : E → E} {oracle' : F → F}
    (horacle : ∀ x, oracle' (T.map x) = T.map (oracle x))
    {start : E} {N : ℕ} (run : WolfeRun oracle start N) :
    WolfeRun oracle' (T.map start) N where
  point m := T.map (run.point m)
  corral m := T.map '' run.corral m
  minorCount := run.minorCount
  initial := congrArg T.map run.initial
  initial_corral := by rw [run.initial_corral, Set.image_singleton]
  step m hm := T.majorCycle_map horacle (run.step m hm)
  terminal := by
    rw [horacle, T.norm_sq, T.inner_eq]
    linarith [mul_le_mul_of_nonneg_left run.terminal T.scale_pos.le]

end AffineNormTransfer
end
end SPLP
