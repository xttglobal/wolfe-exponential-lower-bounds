/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BaseRootPerturbation
import SPLP.ExtremeSegmentLine

/-! Every nondegenerate segment face of a submodular base polytope is
parallel to a coordinate root. No normalization, simplex, full dimension,
edge-direction hypothesis, or exposed-face hypothesis is required. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

theorem base_edge_root {f : Finset α → ℝ} (hf : IsSubmodular f)
    {x y : EuclideanSpace ℝ α} (hne : x ≠ y)
    (hedge : IsExtreme ℝ (basePolytope f) (segment ℝ x y)) :
    ∃ i j, ∃ t : ℝ, i ≠ j ∧ 0 < t ∧ x - y = t • rootVector i j := by
  have hx := hedge.subset (left_mem_segment ℝ x y)
  have hy := hedge.subset (right_mem_segment ℝ x y)
  obtain ⟨i, j, ε, hij, hi, _, hε, hu, hv⟩ := midpoint_root_segment hf hx hy hne
  obtain ⟨t, ht⟩ := extreme_segment_midpoint_line hedge hu hv
  have hcoord := congrArg (fun z : EuclideanSpace ℝ α => z i) ht
  simp [rootVector, hij, PiLp.smul_apply, smul_eq_mul] at hcoord
  have htpos : 0 < t := by
    have hmul : 0 < t * (x - y) i := by
      change 0 < t * (x i - y i)
      linarith
    exact (mul_pos_iff_of_pos_right hi).mp hmul
  refine ⟨i, j, ε / t, hij, div_pos hε htpos, ?_⟩
  have hscaled := congrArg (fun z => t⁻¹ • z) ht
  simpa only [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, ← div_eq_inv_mul]
    using hscaled.symm

/-- The affine hyperplane assertion applies to every base point, including
degenerate bases and without a submodularity assumption. -/
theorem base_subset_total_hyperplane (f : Finset α → ℝ) :
    basePolytope f ⊆ {x : EuclideanSpace ℝ α | ∑ i, x i = f Finset.univ} :=
  fun _ hx => hx.1

end
end SPLP.Submodular
