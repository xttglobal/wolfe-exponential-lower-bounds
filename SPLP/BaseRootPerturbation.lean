/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BaseTightSets

namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def center (x y : EuclideanSpace ℝ α) : EuclideanSpace ℝ α := (1 / 2 : ℝ) • (x + y)

theorem center_mem_base {f : Finset α → ℝ} {x y : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope f) (hy : y ∈ basePolytope f) : center x y ∈ basePolytope f := by
  constructor
  · change subsetSum Finset.univ (center x y) = f Finset.univ
    have hx' : subsetSum Finset.univ x = f Finset.univ := hx.1
    have hy' : subsetSum Finset.univ y = f Finset.univ := hy.1
    simp only [center, map_smul, map_add, smul_eq_mul, hx', hy']
    ring
  · intro S
    change subsetSum S (center x y) ≤ f S
    have hx' : subsetSum S x ≤ f S := hx.2 S
    have hy' : subsetSum S y ≤ f S := hy.2 S
    simp only [center, map_smul, map_add, smul_eq_mul]
    linarith

theorem tight_center_difference {f : Finset α → ℝ} {x y : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope f) (hy : y ∈ basePolytope f)
    {S : Finset α} (hS : Tight f (center x y) S) : subsetSum S (x - y) = 0 := by
  have hx' : subsetSum S x ≤ f S := hx.2 S
  have hy' : subsetSum S y ≤ f S := hy.2 S
  change subsetSum S (center x y) = f S at hS
  simp only [center, map_smul, map_add, smul_eq_mul] at hS
  rw [map_sub]
  linarith

/-- If no tight subset separates i and j, an actual two-sided root
segment through x lies in the base. The uniform radius is chosen from
finitely many positive slacks; no numerical feasibility check is used. -/
theorem root_segment {f : Finset α → ℝ} {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope f) (i j : α)
    (hpair : ∀ S, Tight f x S → (i ∈ S ↔ j ∈ S)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → x + t • rootVector i j ∈ basePolytope f := by
  let margin (S : Finset α) : ℝ := if Tight f x S then 1 else f S - subsetSum S x
  have hm (S : Finset α) : 0 < margin S := by
    unfold margin
    split_ifs with hS
    · norm_num
    · have hle : subsetSum S x ≤ f S := hx.2 S
      have hne : subsetSum S x ≠ f S := hS
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨S₀, _, hmin⟩ := (Finset.univ : Finset (Finset α)).exists_min_image margin Finset.univ_nonempty
  refine ⟨margin S₀ / 2, by linarith [hm S₀], ?_⟩
  intro t ht
  obtain ⟨ht0, ht1⟩ := abs_le.mp ht
  constructor
  · change subsetSum Finset.univ (x + t • rootVector i j) = f Finset.univ
    have hx' : subsetSum Finset.univ x = f Finset.univ := hx.1
    simp [map_add, map_smul, root_subset_sum, hx']
  · intro S
    change subsetSum S (x + t • rootVector i j) ≤ f S
    rw [map_add, map_smul, smul_eq_mul, root_subset_sum]
    by_cases hS : Tight f x S
    · have he := hpair S hS
      change subsetSum S x = f S at hS
      simp only [he, sub_self, mul_zero, add_zero, hS, le_refl]
    · have hbound := hmin S (Finset.mem_univ S)
      simp only [margin, if_neg hS] at hbound
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp only [hi, hj, if_true, if_false] <;>
        nlinarith [hm S₀]

/-- Any distinct base points have a midpoint with a two-sided feasible
root direction whose endpoints have opposite signs in their difference. -/
theorem midpoint_root_segment {f : Finset α → ℝ} (hf : IsSubmodular f)
    {x y : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f) (hy : y ∈ basePolytope f)
    (hne : x ≠ y) :
    ∃ i j, ∃ ε : ℝ, i ≠ j ∧ 0 < (x - y) i ∧ (x - y) j < 0 ∧ 0 < ε ∧
      center x y + ε • rootVector i j ∈ basePolytope f ∧
      center x y - ε • rootVector i j ∈ basePolytope f := by
  have hc := center_mem_base hx hy
  obtain ⟨i, j, hi, hj, hpair⟩ := tight_exchange_pair hf hc (sub_ne_zero.mpr hne)
    (fun _ hS => tight_center_difference hx hy hS)
  obtain ⟨ε, hε, hs⟩ := root_segment hc i j hpair
  refine ⟨i, j, ε, ?_, hi, hj, hε, hs ε (by rw [abs_of_pos hε]), ?_⟩
  · intro he; subst j; linarith
  · simpa only [neg_smul, sub_eq_add_neg] using hs (-ε) (by rw [abs_neg, abs_of_pos hε])

end
end SPLP.Submodular
