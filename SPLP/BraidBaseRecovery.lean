/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BraidSupportSubmodular

namespace SPLP.Braid
noncomputable section
open scoped Classical
open Submodular
variable {α : Type} [Fintype α] [DecidableEq α]

theorem compatible_total {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P)
    {x : EuclideanSpace ℝ α} (hx : x ∈ P) :
    subsetSum Finset.univ x = support P Finset.univ := by
  obtain ⟨rank, hrank, _⟩ := exists_sorted_rank (0 : EuclideanSpace ℝ α)
  obtain ⟨v, hv, hopt⟩ := hP rank hrank
  have hneg : negativeIndicator (Finset.univ : Finset α) ∈ chamber rank := by
    intro i j _
    simp [negativeIndicator]
  have hpos : -negativeIndicator (Finset.univ : Finset α) ∈ chamber rank := by
    intro i j _
    simp [negativeIndicator]
  have hlo := hopt hpos x hx
  have hhi := hopt hneg x hx
  rw [inner_negativeIndicator, inner_negativeIndicator] at hhi
  rw [inner_neg_right, inner_neg_right, inner_negativeIndicator, inner_negativeIndicator] at hlo
  rw [support_eq_of_indicator hv (hopt hneg)]
  linarith

theorem subset_base_support {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P) :
    P ⊆ basePolytope (support P) := by
  intro x hx
  exact ⟨compatible_total hP hx, fun S => subsetSum_le_support hP hx S⟩

/-- A common chamber minimizer is forced to be the marginal vector of
the recovered set function, since every rank cut is saturated. -/
theorem chamber_point_eq_greedy {P : Set (EuclideanSpace ℝ α)}
    {rank : α → ℕ} (hrank : Function.Injective rank)
    {v : EuclideanSpace ℝ α} (hv : v ∈ P)
    (hopt : chamber rank ⊆ normalCone P v) :
    v = greedyVertex (support P) rank := by
  have hcut (n : ℕ) : support P (cut rank n) = subsetSum (cut rank n) v :=
    support_eq_of_indicator hv (hopt (indicator_cut_mem rank n))
  ext i
  have hi : i ∉ cut rank (rank i) := by simp
  have h0 := hcut (rank i)
  have h1 := hcut (rank i + 1)
  rw [cut_succ hrank rfl] at h1
  simp only [subsetSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_insert hi] at h0 h1
  change v i = support P (insert i (cut rank (rank i))) - support P (cut rank (rank i))
  linarith

/-- A point whose normal cone contains an entire chamber really is a
vertex. Thus compatibility is literally a condition on vertex normal
cones, even though its initial definition allowed any point of the set. -/
theorem chamber_point_extreme {P : Set (EuclideanSpace ℝ α)}
    {rank : α → ℕ} (hrank : Function.Injective rank)
    {v : EuclideanSpace ℝ α} (hv : v ∈ P)
    (hopt : chamber rank ⊆ normalCone P v) : v ∈ P.extremePoints ℝ := by
  refine ⟨hv, ?_⟩
  intro x hx z hz hseg
  obtain ⟨a, b, ha, hb, hab, hpoint⟩ := hseg
  have hoptx : chamber rank ⊆ normalCone P x := by
    intro y hy u hu
    have hlowz := hopt hy z hz
    have he := congrArg (fun t => inner ℝ t y) hpoint
    simp only [inner_add_left, real_inner_smul_left] at he
    have hscale : a * inner ℝ v y + b * inner ℝ v y = inner ℝ v y := by
      rw [← add_mul, hab, one_mul]
    have hmul : a * inner ℝ x y ≤ a * inner ℝ v y := by
      linarith [mul_le_mul_of_nonneg_left hlowz hb.le]
    have hle : inner ℝ x y ≤ inner ℝ v y := (mul_le_mul_iff_right₀ ha).mp hmul
    exact hle.trans (hopt hy u hu)
  rw [chamber_point_eq_greedy hrank hx hoptx, chamber_point_eq_greedy hrank hv hopt]

theorem compatible_iff_vertex_cones (P : Set (EuclideanSpace ℝ α)) :
    Compatible P ↔ ∀ rank : α → ℕ, Function.Injective rank →
      ∃ v ∈ P.extremePoints ℝ, chamber rank ⊆ normalCone P v := by
  constructor
  · intro hP rank hrank
    obtain ⟨v, hv, hopt⟩ := hP rank hrank
    exact ⟨v, chamber_point_extreme hrank hv hopt, hopt⟩
  · intro hP rank hrank
    obtain ⟨v, hv, hopt⟩ := hP rank hrank
    exact ⟨v, hv.1, hopt⟩

/-- Every closed convex braid-compatible set is precisely the base of
its subset-sum support function. This proves the converse from geometry,
including normalization and submodularity of the constructed function. -/
theorem base_support_eq {P : Set (EuclideanSpace ℝ α)}
    (hP : Compatible P) (hconv : Convex ℝ P) (hclosed : IsClosed P) :
    basePolytope (support P) = P := by
  apply Set.Subset.antisymm ?_ (subset_base_support hP)
  intro x hx
  by_contra hnot
  obtain ⟨y, hy⟩ := exists_separating_objective hconv hclosed hnot
  obtain ⟨rank, hrank, hsort⟩ := exists_sorted_rank y
  obtain ⟨v, hv, hopt⟩ := hP rank hrank
  have hmin := (greedy_minimizes (support_submodular hP) (support_empty hP)
    hrank y hsort).2 x hx
  rw [← chamber_point_eq_greedy hrank hv hopt] at hmin
  exact (not_lt_of_ge hmin) (hy v hv)

theorem generalizedPermutohedron_is_base {P : Set (EuclideanSpace ℝ α)}
    (hP : IsGeneralizedPermutohedron P) :
    IsSubmodular (support P) ∧ support P ∅ = 0 ∧ basePolytope (support P) = P := by
  obtain ⟨⟨V, hV, hHull⟩, hcompat⟩ := hP
  refine ⟨support_submodular hcompat, support_empty hcompat,
    base_support_eq hcompat ?_ ?_⟩
  · rw [hHull]; exact convex_convexHull ℝ _
  · rw [hHull]; exact V.finite_toSet.isClosed_convexHull ℝ

end
end SPLP.Braid
