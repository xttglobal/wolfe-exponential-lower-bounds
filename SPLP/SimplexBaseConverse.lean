/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexBaseFunctions

namespace SPLP.Submodular
noncomputable section
open scoped Classical Pointwise
variable {α : Type} [Fintype α] [DecidableEq α]

theorem subsetSum_translated (p : EuclideanSpace ℝ α) (w : ℝ) (i : α) (S : Finset α) :
    subsetSum S (RegularSimplex.translatedVertex p w i) = subsetSum S p + w * if i ∈ S then 1 else 0 := by
  simp [RegularSimplex.translatedVertex, map_add, map_smul, subsetSum, Finset.sum_ite_eq']

theorem positiveSimplex_vertex (p : EuclideanSpace ℝ α) {w : ℝ} (hw : 0 ≤ w)
    {Q : Finset α} {i : α} (hi : i ∈ Q) :
    RegularSimplex.translatedVertex p w i ∈ basePolytope (positiveSimplexFunction p w Q) := by
  constructor
  · change subsetSum Finset.univ (RegularSimplex.translatedVertex p w i) = _
    rw [subsetSum_translated, positiveSimplex_univ p w ⟨i, hi⟩]
    simp
  · intro S
    change subsetSum S (RegularSimplex.translatedVertex p w i) ≤ _
    rw [subsetSum_translated]
    by_cases hiS : i ∈ S
    · have hh : (S ∩ Q).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨hiS, hi⟩⟩
      simp [positiveSimplexFunction, hit, hh, hiS]
    · simp only [positiveSimplexFunction, if_neg hiS, mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg hw (hit_bounds Q S).1)

theorem positiveSimplex_coordinate_lower {p : EuclideanSpace ℝ α} {w : ℝ} (hw : 0 < w)
    {Q : Finset α} (hQ : Q.Nonempty) {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope (positiveSimplexFunction p w Q)) (i : α) : p i ≤ x i := by
  let S := Finset.univ \ ({i} : Finset α)
  have hc : subsetSum S x ≤ subsetSum S p + w * hit Q S := hx.2 S
  have hh := mul_le_mul_of_nonneg_left (hit_bounds Q S).2 hw.le
  have hxs : subsetSum S x + x i = subsetSum Finset.univ x := by
    simpa [subsetSum, S] using Finset.sum_sdiff (f := fun j => x j) (Finset.subset_univ ({i} : Finset α))
  have hps : subsetSum S p + p i = subsetSum Finset.univ p := by
    simpa [subsetSum, S] using Finset.sum_sdiff (f := fun j => p j) (Finset.subset_univ ({i} : Finset α))
  have ht : subsetSum Finset.univ x = subsetSum Finset.univ p + w := by
    have ht' : subsetSum Finset.univ x = positiveSimplexFunction p w Q Finset.univ := hx.1
    rwa [positiveSimplex_univ p w hQ] at ht'
  linarith

theorem positiveSimplex_outside {p : EuclideanSpace ℝ α} {w : ℝ} (hw : 0 < w)
    {Q : Finset α} (hQ : Q.Nonempty) {x : EuclideanSpace ℝ α}
    (hx : x ∈ basePolytope (positiveSimplexFunction p w Q)) {i : α} (hi : i ∉ Q) : x i = p i := by
  have hlo := positiveSimplex_coordinate_lower hw hQ hx i
  have hup := hx.2 {i}
  simp [positiveSimplexFunction, subsetSum, hit, hi] at hup
  exact le_antisymm hup hlo

theorem positiveSimplex_base (p : EuclideanSpace ℝ α) {w : ℝ} (hw : 0 < w)
    {Q : Finset α} (hQ : Q.Nonempty) :
    basePolytope (positiveSimplexFunction p w Q) =
      convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex p w i)) := by
  apply Set.Subset.antisymm
  · intro x hx
    let v : α → ℝ := fun i => (x i - p i) / w
    have hv (i : α) : 0 ≤ v i := div_nonneg (sub_nonneg.mpr (positiveSimplex_coordinate_lower hw hQ hx i)) hw.le
    have hv0 (i : α) (hi : i ∉ Q) : v i = 0 := by simp [v, positiveSimplex_outside hw hQ hx hi]
    have hsall : ∑ i, v i = 1 := by
      have ht : (∑ i, x i) = (∑ i, p i) + w := by
        simpa [positiveSimplex_univ p w hQ, subsetSum] using hx.1
      simp only [v, ← Finset.sum_div, Finset.sum_sub_distrib, ht]
      field_simp [hw.ne'] <;> ring
    have hs : ∑ i ∈ Q, v i = 1 :=
      (Finset.sum_subset (Finset.subset_univ Q) (fun i _ hi => hv0 i hi)).trans hsall
    have hpt : weightedPoint (RegularSimplex.translatedVertex p w) Q v = x := by
      rw [RegularSimplex.translated_eq p hw.ne']
      ext i
      rw [RegularSimplex.weighted_apply, hs]
      by_cases hi : i ∈ Q
      · simp only [if_pos hi, PiLp.smul_apply, smul_eq_mul, one_mul, v]
        field_simp [hw.ne'] <;> ring
      · simp only [if_neg hi, PiLp.smul_apply, smul_eq_mul, one_mul, add_zero]
        rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
        exact (positiveSimplex_outside hw hQ hx hi).symm
    apply mem_convexHull_of_exists_fintype (fun i : Q => v i.val)
      (fun i : Q => RegularSimplex.translatedVertex p w i) (fun i => hv i.val)
      (by simpa only [Finset.sum_coe_sort] using hs) (fun i => Set.mem_range_self i)
    exact (Finset.sum_coe_sort Q (fun i : α => v i • RegularSimplex.translatedVertex p w i)).trans hpt
  · apply convexHull_min
    · rintro x ⟨i, rfl⟩
      exact positiveSimplex_vertex p hw.le i.property
    · exact basePolytope_convex _

theorem negativeSimplex_base (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w < 0)
    {Q : Finset α} (hQ : Q.Nonempty) :
    basePolytope (negativeSimplexFunction p w Q) =
      convexHull ℝ (Set.range (fun i : Q => RegularSimplex.translatedVertex p w i)) := by
  have hrange : Set.range (fun i : Q => RegularSimplex.translatedVertex p w i) =
      -Set.range (fun i : Q => RegularSimplex.translatedVertex (-p) (-w) i) := by
    rw [← Set.image_neg_eq_neg]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨RegularSimplex.translatedVertex (-p) (-w) i, Set.mem_range_self i, ?_⟩
      simp [RegularSimplex.translatedVertex, add_comm]
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      simp [RegularSimplex.translatedVertex, add_comm]
  rw [negativeSimplex_dual p w hQ, hrange, convexHull_neg,
    ← positiveSimplex_base (-p) (neg_pos.mpr hw) hQ]
  ext x
  have h := baseDual_mem (positiveSimplex_empty (-p) (-w) Q) (-x)
  simpa using h

end
end SPLP.Submodular
