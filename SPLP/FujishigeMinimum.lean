/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BaseRootPerturbation
import SPLP.SimplexBaseFunctions
import SPLP.FullCorrectionFiniteBound

/-! The general cited minimum-norm-base theorem. Tight sets and a one-sided
root perturbation suffice; no general exchange-capacity algorithm is needed. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

/-- If every tight set containing i contains j, mass can move from j to i. -/
theorem root_forward_feasible {f : Finset α → ℝ} {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope f) (i j : α)
    (hpair : ∀ S, Tight f x S → i ∈ S → j ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • rootVector i j ∈ basePolytope f := by
  let margin (S : Finset α) : ℝ := if Tight f x S then 1 else f S - subsetSum S x
  have hm (S : Finset α) : 0 < margin S := by
    unfold margin
    split_ifs with hS
    · norm_num
    · exact sub_pos.mpr (lt_of_le_of_ne (hx.2 S) hS)
  obtain ⟨S₀, _, hmin⟩ :=
    (Finset.univ : Finset (Finset α)).exists_min_image margin Finset.univ_nonempty
  refine ⟨margin S₀ / 2, by linarith [hm S₀], ?_⟩
  constructor
  · change subsetSum Finset.univ (x + (margin S₀ / 2) • rootVector i j) = f Finset.univ
    have ht : subsetSum Finset.univ x = f Finset.univ := hx.1
    simp [map_add, map_smul, root_subset_sum, ht]
  · intro S
    change subsetSum S (x + (margin S₀ / 2) • rootVector i j) ≤ f S
    rw [map_add, map_smul, smul_eq_mul, root_subset_sum]
    by_cases hS : Tight f x S
    · have hp := hpair S hS
      change subsetSum S x = f S at hS
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp only [hi, hj, if_true, if_false] <;> first
        | exact False.elim (hj (hp hi))
        | nlinarith [hm S₀]
    · have hb := hmin S (Finset.mem_univ S)
      simp only [margin, if_neg hS] at hb
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp only [hi, hj, if_true, if_false] <;> nlinarith [hm S₀]

/-- At a norm minimum the least tight set containing i has no larger coordinate. -/
theorem least_tight_coordinate_le {f : Finset α → ℝ} {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope f)
    (hcert : ∀ z ∈ basePolytope f, ‖x‖ ^ 2 ≤ inner ℝ z x)
    {i : α} {C : Finset α}
    (hleast : ∀ S, Tight f x S → i ∈ S → C ⊆ S)
    {j : α} (hj : j ∈ C) : x j ≤ x i := by
  obtain ⟨ε, hε, hz⟩ := root_forward_feasible hx i j
    (fun S hS hi => hleast S hS hi hj)
  have h := hcert _ hz
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hr : inner ℝ (rootVector i j) x = x i - x j := by
    rw [real_inner_comm]
    exact inner_root x i j
  rw [hr] at h
  nlinarith

def negativeSet (x : EuclideanSpace ℝ α) : Finset α :=
  Finset.univ.filter (fun i => x i < 0)

theorem negativeSet_tight {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {x : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f)
    (hcert : ∀ z ∈ basePolytope f, ‖x‖ ^ 2 ≤ inner ℝ z x) :
    Tight f x (negativeSet x) := by
  choose C hC hiC hleast using (fun i => exists_least_tight hf hx i)
  have hsub : ∀ i ∈ negativeSet x, C i ⊆ negativeSet x := by
    intro i hi j hj
    have hi' : x i < 0 := (Finset.mem_filter.mp hi).2
    have hj' := least_tight_coordinate_le hx hcert (hleast i) hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hj' hi'⟩
  have ht : ∀ A : Finset α, Tight f x (A.biUnion C) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [Tight, subsetSum, h0]
    | @insert i A hi ih =>
        rw [Finset.biUnion_insert]
        exact (tight_union_inter hf hx (hC i) ih).1
  have he : (negativeSet x).biUnion C = negativeSet x := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp hj
      exact hsub i hi hj
    · intro hj
      exact Finset.mem_biUnion.mpr ⟨j, hj, hiC j⟩
  rw [← he]
  exact ht _

/-- Fujishige's minimum-norm-base theorem, on the literal subset-inequality base.
The conclusion compares with every subset, not only subsets of the negative set. -/
theorem minimum_norm_base_minimizes {f : Finset α → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {x : EuclideanSpace ℝ α} (hx : x ∈ basePolytope f)
    (hmin : ∀ z ∈ basePolytope f, ‖x‖ ≤ ‖z‖) :
    ∀ S : Finset α, f (negativeSet x) ≤ f S := by
  have hh : convexHull ℝ (basePolytope f) = basePolytope f :=
    (basePolytope_convex f).convexHull_eq
  have hcert : ∀ z ∈ basePolytope f, ‖x‖ ^ 2 ≤ inner ℝ z x :=
    FullCorrection.certificate_of_minimum (by rwa [hh]) (by rwa [hh])
  have hN := negativeSet_tight hf h0 hx hcert
  intro S
  have hleft : (∑ i ∈ negativeSet x, x i) ≤ ∑ i ∈ S ∩ negativeSet x, x i := by
    have hs := Finset.sum_sdiff (f := fun i => x i)
      (Finset.inter_subset_right : S ∩ negativeSet x ⊆ negativeSet x)
    have hn : (∑ i ∈ negativeSet x \ (S ∩ negativeSet x), x i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      exact le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    linarith
  have hright : (∑ i ∈ S ∩ negativeSet x, x i) ≤ ∑ i ∈ S, x i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    intro i hi hnot
    have hn : i ∉ negativeSet x := fun hn => hnot (Finset.mem_inter.mpr ⟨hi, hn⟩)
    exact le_of_not_gt (fun hn' => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩))
  change (∑ i ∈ negativeSet x, x i) = f (negativeSet x) at hN
  exact hN ▸ (hleft.trans hright).trans (hx.2 S)

end
end SPLP.Submodular
