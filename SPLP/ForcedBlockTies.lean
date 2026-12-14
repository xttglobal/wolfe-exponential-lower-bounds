/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.DirectSumOracle
import SPLP.StarProjection

/-! The general forced-tie proposition. Only the actual affine-minimum
property of a corral is used, so affine independence and positivity need not
be repeated as stronger hypotheses. -/
namespace SPLP
noncomputable section

theorem affine_minimum_difference {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {y X Y : E} (hy : y ∈ affineSpan ℝ C)
    (hmin : ∀ z ∈ affineSpan ℝ C, ‖y‖ ≤ ‖z‖) (hX : X ∈ C) (hY : Y ∈ C) :
    inner ℝ y (X - Y) = 0 := by
  have h := affine_minimum_inner (affineSpan ℝ C) hy hmin
  rw [real_inner_comm, inner_sub_left, h X (subset_affineSpan ℝ C hX),
    h Y (subset_affineSpan ℝ C hY), sub_self]

namespace DirectSum
open scoped Classical
variable {ι : Type} {α : ι → Type} [Fintype ι] [∀ t, Fintype (α t)]

/-- Remark `rem:tieforced`, for arbitrary finite normalized blocks.
Submodularity is not needed for this implication: the result holds for all
normalized block functions whenever the stated affine minimum exists. -/
theorem forced_tie (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    {C : Set (EuclideanSpace ℝ (Sigma α))} {y X Y : EuclideanSpace ℝ (Sigma α)}
    (hC : C ⊆ basePolytope (setFunction f))
    (hy : y ∈ affineSpan ℝ C) (hmin : ∀ z ∈ affineSpan ℝ C, ‖y‖ ≤ ‖z‖)
    (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) (t : ι)
    (houtside : ∀ s, s ≠ t → restrict X s = restrict Y s) :
    inner ℝ y (X - Y) = 0 ∧
    inner ℝ (restrict y t) (restrict X t - restrict Y t) = 0 ∧
    restrict X t ≠ restrict Y t ∧
    inner ℝ (restrict X t) (restrict y t) = inner ℝ (restrict Y t) (restrict y t) ∧
    (∀ w, UniqueLinearMinimum (basePolytope (f t)) (restrict y t) w →
      w ∈ (basePolytope (f t)).extremePoints ℝ ∧
      inner ℝ w (restrict y t) < inner ℝ (restrict X t) (restrict y t) ∧
      inner ℝ w (restrict y t) < inner ℝ (restrict Y t) (restrict y t)) ∧
    (∀ w, UniqueLinearMinimum (basePolytope (setFunction f)) y w →
      restrict w t ∈ (basePolytope (f t)).extremePoints ℝ ∧
      inner ℝ (restrict w t) (restrict y t) < inner ℝ (restrict X t) (restrict y t) ∧
      inner ℝ (restrict w t) (restrict y t) < inner ℝ (restrict Y t) (restrict y t)) := by
  have horth := affine_minimum_difference hy hmin hX hY
  have hloc : inner ℝ (restrict y t) (restrict X t - restrict Y t) = 0 := by
    rw [real_inner_comm, ← inner_difference X Y y t houtside, real_inner_comm]
    exact horth
  have hdiff : restrict X t ≠ restrict Y t := by
    intro he
    apply hne
    ext i
    rcases i with ⟨s, i⟩
    have hs : restrict X s = restrict Y s := by
      by_cases hst : s = t
      · subst s; exact he
      · exact houtside s hst
    exact congrArg (fun z => z i) hs
  have htie : inner ℝ (restrict X t) (restrict y t) = inner ℝ (restrict Y t) (restrict y t) := by
    rw [real_inner_comm, inner_sub_left, sub_eq_zero] at hloc
    exact hloc
  have hXt := (base_iff f h0 X).mp (hC hX) t
  have hYt := (base_iff f h0 Y).mp (hC hY) t
  refine ⟨horth, hloc, hdiff, htie, ?_, ?_⟩
  · intro w hw
    exact hw.third_vertex hXt hYt hdiff htie
  · intro w hw
    exact (uniqueMinimum_restrict f h0 hw t).third_vertex hXt hYt hdiff htie

/-- In particular a block with only the two tied vertices cannot admit a
unique oracle minimizer. This does not depend on its segment length. -/
theorem not_unique_of_two_vertices (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    {C : Set (EuclideanSpace ℝ (Sigma α))} {y X Y : EuclideanSpace ℝ (Sigma α)}
    (hC : C ⊆ basePolytope (setFunction f))
    (hy : y ∈ affineSpan ℝ C) (hmin : ∀ z ∈ affineSpan ℝ C, ‖y‖ ≤ ‖z‖)
    (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) (t : ι)
    (houtside : ∀ s, s ≠ t → restrict X s = restrict Y s)
    (hvertices : (basePolytope (f t)).extremePoints ℝ ⊆ {restrict X t, restrict Y t}) :
    ¬∃ w, UniqueLinearMinimum (basePolytope (setFunction f)) y w := by
  rintro ⟨w, hw⟩
  obtain ⟨hext, hltX, hltY⟩ := (forced_tie f h0 hC hy hmin hX hY hne t houtside).2.2.2.2.2 w hw
  rcases hvertices hext with he | he
  · rw [he] at hltX; exact (lt_irrefl _ hltX)
  · have he' : restrict w t = restrict Y t := he
    rw [he'] at hltY; exact (lt_irrefl _ hltY)

end DirectSum
end
end SPLP
