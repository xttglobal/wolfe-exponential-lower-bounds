/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SubmodularAdjacent
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Greedy swaps certify root directions in the actual affine hull.
Full zero-sum direction excludes every nontrivial fixed coordinate block. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical Pointwise
variable {α : Type} [Fintype α] [DecidableEq α]

def subsetSum (S : Finset α) : EuclideanSpace ℝ α →ₗ[ℝ] ℝ where
  toFun x := ∑ i ∈ S, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

def zeroSum : Submodule ℝ (EuclideanSpace ℝ α) :=
  (ℝ ∙ (Star.ones : EuclideanSpace ℝ α))ᗮ

theorem mem_zeroSum (x : EuclideanSpace ℝ α) : x ∈ zeroSum ↔ ∑ i, x i = 0 := by
  rw [zeroSum, Submodule.mem_orthogonal_singleton_iff_inner_right, Star.inner_ones]
  rfl

theorem direction_le_kernel_of_constant {C : Set (EuclideanSpace ℝ α)}
    (L : EuclideanSpace ℝ α →ₗ[ℝ] ℝ) {a : ℝ} (h : ∀ x ∈ C, L x = a) :
    (affineSpan ℝ C).direction ≤ L.ker := by
  rw [direction_affineSpan, vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro z ⟨x, hx, y, hy, rfl⟩
  change L (x - y) = 0
  rw [map_sub, h x hx, h y hy, sub_self]

theorem base_direction_le_zeroSum (f : Finset α → ℝ) :
    (affineSpan ℝ (basePolytope f)).direction ≤ zeroSum := by
  intro x hx
  apply (mem_zeroSum x).mpr
  exact direction_le_kernel_of_constant (subsetSum Finset.univ) (fun _ hx => hx.1) hx

theorem root_total (i j : α) : ∑ a, rootVector i j a = 0 := by
  simp [rootVector, Finset.sum_sub_distrib]

theorem root_subset_sum (i j : α) (S : Finset α) :
    subsetSum S (rootVector i j) = (if i ∈ S then 1 else 0) - if j ∈ S then 1 else 0 := by
  simp [subsetSum, rootVector, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- A positive empty-prefix defect already puts its root in the direction
of the base. Rigidity at every prefix is unnecessary for affine dimension. -/
theorem root_mem_base_direction {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {i j : α} (hij : i ≠ j) (hd : 0 < defect f i j ∅) :
    rootVector i j ∈ (affineSpan ℝ (basePolytope f)).direction := by
  let price : EuclideanSpace ℝ α := WithLp.toLp 2 (fun a => if a = i ∨ a = j then 0 else 1)
  have hp : price i = price j := by simp [price]
  obtain ⟨rank, hrank, hadj, hsort⟩ := exists_sorted_adjacent price hij hp
  have hP : orderPrefix rank i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hr : rank a < rank i := (Finset.mem_filter.mp ha).2
    by_cases hai : a = i
    · subst a; exact (lt_irrefl _ hr)
    by_cases haj : a = j
    · subst a; exact (not_lt_of_gt hadj.1) hr
    have h := hsort a i hr
    norm_num [price, hai, haj] at h
  have hmem := AffineSubspace.vsub_mem_direction
    (mem_affineSpan ℝ (greedy_mem_base hf h0 hrank))
    (mem_affineSpan ℝ (greedy_mem_base hf h0 (swapRank_injective hrank i j)))
  change greedyVertex f rank - greedyVertex f (swapRank rank i j) ∈
    (affineSpan ℝ (basePolytope f)).direction at hmem
  rw [adjacent_difference f hrank hadj, hP] at hmem
  exact (Submodule.smul_mem_iff _ hd.ne').mp hmem

theorem zeroSum_finrank [Nonempty α] :
    Module.finrank ℝ (zeroSum : Submodule ℝ (EuclideanSpace ℝ α)) = Fintype.card α - 1 := by
  have ho : (Star.ones : EuclideanSpace ℝ α) ≠ 0 := by
    intro h
    have hi := congrArg (fun x => x (Classical.choice (inferInstance : Nonempty α))) h
    simpa [Star.ones] using hi
  have h := (ℝ ∙ (Star.ones : EuclideanSpace ℝ α)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton ho, finrank_euclideanSpace] at h
  change 1 + Module.finrank ℝ (zeroSum : Submodule ℝ (EuclideanSpace ℝ α)) = Fintype.card α at h
  omega

/-- A full zero-sum affine direction rules out a fixed sum on any proper
nonempty coordinate block, hence every nontrivial coordinate direct sum. -/
theorem no_fixed_block_of_full_direction {f : Finset α → ℝ}
    (hdir : (affineSpan ℝ (basePolytope f)).direction = zeroSum)
    (S : Finset α) (hS : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ¬∃ a : ℝ, ∀ x ∈ basePolytope f, subsetSum S x = a := by
  rintro ⟨a, ha⟩
  obtain ⟨i, hi⟩ := hS
  have hex : ∃ j, j ∉ S := by
    by_contra h
    apply hproper
    ext j; simp only [Finset.mem_univ, iff_true]
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have hroot : rootVector i j ∈ (affineSpan ℝ (basePolytope f)).direction := by
    rw [hdir, mem_zeroSum]; exact root_total i j
  have hzero := direction_le_kernel_of_constant (subsetSum S) ha hroot
  change subsetSum S (rootVector i j) = 0 at hzero
  rw [root_subset_sum] at hzero
  simp [hi, hj] at hzero

/-- A representation as a sum of functions on two disjoint nonempty blocks
forces a forbidden block equality. No submodularity assumption on the
purported factors is needed. Any finer partition groups into this form. -/
theorem no_split_function_of_full_direction {f : Finset α → ℝ}
    (hdir : (affineSpan ℝ (basePolytope f)).direction = zeroSum)
    (S : Finset α) (hS : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ¬∃ g h : Finset α → ℝ, g ∅ = 0 ∧ h ∅ = 0 ∧
      ∀ T, f T = g (T ∩ S) + h (T \ S) := by
  rintro ⟨g, h, hg, hh, heq⟩
  apply no_fixed_block_of_full_direction hdir S hS hproper
  refine ⟨f S, ?_⟩
  intro x hx
  have hfull : f Finset.univ = f S + f (Finset.univ \ S) := by
    simp [heq, hg, hh]
  have hle := hx.2 S
  have hcomp := hx.2 (Finset.univ \ S)
  have hsum := Finset.sum_sdiff (f := fun i => x i) (Finset.subset_univ S)
  have ht := hx.1
  change (∑ i ∈ S, x i) = f S
  linarith

/-- A proper fixed block sum removes at least one further dimension beyond
the total-sum equation. -/
theorem dimension_le_of_fixed_block [Nonempty α] {f : Finset α → ℝ}
    (S : Finset α) (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    {a : ℝ} (ha : ∀ x ∈ basePolytope f, subsetSum S x = a) :
    Module.finrank ℝ (affineSpan ℝ (basePolytope f)).direction ≤ Fintype.card α - 2 := by
  have hne : (affineSpan ℝ (basePolytope f)).direction ≠ zeroSum := by
    intro hdir
    exact no_fixed_block_of_full_direction hdir S hS hproper ⟨a, ha⟩
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (base_direction_le_zeroSum f) hne)
  rw [zeroSum_finrank] at hlt
  omega

end
end SPLP.Submodular
