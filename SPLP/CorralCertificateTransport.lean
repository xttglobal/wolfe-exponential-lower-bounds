/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteMajorCertificate
import SPLP.CounterEnlarged
import SPLP.AffineProjectionExistence

namespace SPLP
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict oracle improvement preserves affine independence of any injective
listing of the enlarged corral. No determinant check is needed. -/
theorem IsCorralAt.enlarged_independent {C : Set E} {y v : E}
    (hc : IsCorralAt C y) (hv : inner ℝ v y < ‖y‖ ^ 2)
    (p : ι → E) (hp : Function.Injective p) (hr : Set.range p = insert v C) :
    AffineIndependent ℝ p := by
  classical
  obtain ⟨κ, hκ, q, w, hqrange, hq, _, _, _, hmem, hmin, _⟩ := hc
  have hstationary := affine_minimum_inner (affineSpan ℝ C) hmem hmin
  let q' : Option κ → E := fun i => i.elim v q
  have hq' : AffineIndependent ℝ q' :=
    affineIndependent_insert_improving hq
      (fun i => hstationary _ (subset_affineSpan ℝ C (hqrange ▸ Set.mem_range_self i))) hv
  have hr' : Set.range q' = Set.range p := by
    rw [hr, ← hqrange]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  have hset := hq'.range
  rw [hr'] at hset
  exact hset.of_set_of_injective hp

variable {d : Type} [Fintype d] [DecidableEq ι]

/-- A successful correction returns a corral in the manuscript's actual
sense, which supplies independence for the next improving insertion. -/
theorem MinorCorrection.output_corral {p : ι → EuclideanSpace ℝ d}
    (hp : AffineIndependent ℝ p) {A B : Finset ι} {w u : ι → ℝ} {n : ℕ}
    (run : MinorCorrection p A w B u n) :
    IsCorralAt (maintainedSet p B) (weightedPoint p B u) := by
  classical
  obtain ⟨hproj, hpos⟩ := run.output_projection
  have hr : Set.range (fun i : B => p i.val) = maintainedSet p B := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  refine ⟨B, inferInstance, (fun i : B => p i.val), (fun i : B => u i.val), hr,
    hp.subtype (↑B : Set ι), (fun i => hpos i.val i.property), ?_, ?_,
    weightedPoint_mem_affineSpan hproj.1, hproj.2, ?_⟩
  · exact (Finset.sum_coe_sort B u).trans hproj.1
  · exact Finset.sum_coe_sort B (fun i => u i • p i)
  · exact hproj.unique_point p

end
end SPLP
