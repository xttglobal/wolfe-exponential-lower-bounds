/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexMidpointFace

/-! Root directions are derived from the literal submodular base, not
assumed as a generalized-permutohedron certificate. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

theorem base_simplex_edge_root {f : Finset α → ℝ} (hf : IsSubmodular f)
    {p : κ → EuclideanSpace ℝ α} (hp : AffineIndependent ℝ p)
    (hbase : basePolytope f = convexHull ℝ (Set.range p))
    {a b : κ} (hab : a ≠ b) :
    ∃ i j, ∃ t : ℝ, i ≠ j ∧ 0 < t ∧ p a - p b = t • rootVector i j := by
  have ha : p a ∈ basePolytope f := by rw [hbase]; exact subset_convexHull ℝ _ (Set.mem_range_self a)
  have hb : p b ∈ basePolytope f := by rw [hbase]; exact subset_convexHull ℝ _ (Set.mem_range_self b)
  have hne : p a ≠ p b := fun h => hab (hp.injective h)
  obtain ⟨i, j, ε, hij, hi, hj, hε, hu, hv⟩ := midpoint_root_segment hf ha hb hne
  rw [hbase] at hu hv
  have hc : (1 / 2 : ℝ) • ((center (p a) (p b) + ε • rootVector i j) +
      (center (p a) (p b) - ε • rootVector i j)) = (1 / 2 : ℝ) • (p a + p b) := by
    unfold center
    module
  obtain ⟨t, ht⟩ := simplex_midpoint_line hp hab hu hv hc
  have hvec : ε • rootVector i j = t • (p a - p b) := by
    simpa only [center, add_sub_cancel_left] using ht
  have hcoord := congrArg (fun z : EuclideanSpace ℝ α => z i) hvec
  simp [rootVector, hij, PiLp.smul_apply, smul_eq_mul] at hcoord
  have htpos : 0 < t := by
    have hmul : 0 < t * (p a - p b) i := by
      change 0 < t * (p a i - p b i)
      linarith
    exact (mul_pos_iff_of_pos_right hi).mp hmul
  refine ⟨i, j, ε / t, hij, div_pos hε htpos, ?_⟩
  have hscaled := congrArg (fun z => t⁻¹ • z) hvec
  simpa only [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, ← div_eq_inv_mul] using hscaled.symm

end
end SPLP.Submodular
