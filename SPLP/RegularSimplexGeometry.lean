/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineProjectionExistence
import SPLP.WolfeFixedLabels

/-! Normalize a translated coordinate simplex as w(a+e_i).
The threshold then works for either sign of the nonzero scale w. -/
namespace SPLP.RegularSimplex
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def vertex (a : EuclideanSpace ℝ α) (w : ℝ) (i : α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun j => w * (a j + if j = i then 1 else 0))

def threshold (a : EuclideanSpace ℝ α) (A : Finset α) : ℝ :=
  (1 + ∑ i ∈ A, a i) / A.card

theorem weighted_apply (a : EuclideanSpace ℝ α) (w : ℝ) (A : Finset α)
    (z : α → ℝ) (j : α) :
    weightedPoint (vertex a w) A z j =
      w * ((∑ i ∈ A, z i) * a j + if j ∈ A then z j else 0) := by
  simp only [weightedPoint, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    vertex]
  calc
    _ = ∑ i ∈ A, (w * (z i * a j) + w * (if i = j then z i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i; simp; ring
      · simp [h, Ne.symm h]; ring
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_add]

theorem affineIndependent (a : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≠ 0) :
    AffineIndependent ℝ (vertex a w) := by
  rw [affineIndependent_iff_of_fintype]
  intro z hs hz i
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hz
  have hi := congrArg (fun x : EuclideanSpace ℝ α => x i) hz
  change weightedPoint (vertex a w) Finset.univ z i = 0 at hi
  rw [weighted_apply] at hi
  simp only [hs, zero_mul, Finset.mem_univ, if_true, zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left hw

theorem inner_vertex (a y : EuclideanSpace ℝ α) (w : ℝ) (i : α) :
    inner ℝ (vertex a w i) y = w * inner ℝ a y + w * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vertex]
  calc
    _ = ∑ j, (w * (y j * a j) + if j = i then w * y j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h] <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem threshold_identity (a : EuclideanSpace ℝ α) {A : Finset α} (hA : A.Nonempty) :
    (A.card : ℝ) * threshold a A = 1 + ∑ i ∈ A, a i := by
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold threshold
  field_simp

theorem projection_coefficients {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A : Finset α} {z : α → ℝ} (hz : AffineProjectionOn (vertex a w) A z) :
    ∀ i ∈ A, z i = threshold a A - a i := by
  have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1]; norm_num)
  obtain ⟨j, hj⟩ := hA
  let y := weightedPoint (vertex a w) A z
  have hnormal := affine_minimum_inner _ (weightedPoint_mem_affineSpan hz.1) hz.2
  have hconst (i : α) (hi : i ∈ A) : a i + z i = a j + z j := by
    have h1 := hnormal _ (mem_affineSpan ℝ (show vertex a w i ∈ maintainedSet (vertex a w) A from ⟨i, hi, rfl⟩))
    have h2 := hnormal _ (mem_affineSpan ℝ (show vertex a w j ∈ maintainedSet (vertex a w) A from ⟨j, hj, rfl⟩))
    rw [inner_vertex] at h1 h2
    have he : w * y i = w * y j := by dsimp [y]; linarith
    have he' := mul_left_cancel₀ hw he
    dsimp [y] at he'
    rw [weighted_apply, weighted_apply, hz.1, one_mul, if_pos hi, if_pos hj] at he'
    simpa only [one_mul] using mul_left_cancel₀ hw he'
  have hsum : (A.card : ℝ) * (a j + z j) = 1 + ∑ i ∈ A, a i := by
    calc
      _ = ∑ i ∈ A, (a i + z i) := by
        rw [show (A.card : ℝ) * (a j + z j) = ∑ _i ∈ A, (a j + z j) by simp [mul_add]]
        exact Finset.sum_congr rfl (fun i hi => (hconst i hi).symm)
      _ = _ := by rw [Finset.sum_add_distrib, hz.1]; ring
  have hc : a j + z j = threshold a A := by
    have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨j, hj⟩).ne'
    exact mul_left_cancel₀ hn (hsum.trans (threshold_identity a ⟨j, hj⟩).symm)
  intro i hi
  linarith [hconst i hi]

theorem projection_gap {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A : Finset α} {z : α → ℝ} (hz : AffineProjectionOn (vertex a w) A z)
    {e : α} (he : e ∉ A) :
    ‖weightedPoint (vertex a w) A z‖ ^ 2 -
      inner ℝ (vertex a w e) (weightedPoint (vertex a w) A z) =
      w ^ 2 * (threshold a A - a e) := by
  have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hz.1]; norm_num)
  obtain ⟨i, hi⟩ := hA
  have hn := affine_minimum_inner _ (weightedPoint_mem_affineSpan hz.1) hz.2
    _ (mem_affineSpan ℝ (show vertex a w i ∈ maintainedSet (vertex a w) A from ⟨i, hi, rfl⟩))
  rw [← hn, inner_vertex, inner_vertex, weighted_apply, weighted_apply,
    hz.1, one_mul, if_pos hi, if_neg he, projection_coefficients hw hz i hi]
  ring

theorem improving_iff {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A : Finset α} {z : α → ℝ} (hz : AffineProjectionOn (vertex a w) A z) (e : α) :
    inner ℝ (vertex a w e) (weightedPoint (vertex a w) A z) <
      ‖weightedPoint (vertex a w) A z‖ ^ 2 ↔ e ∉ A ∧ a e < threshold a A := by
  by_cases he : e ∈ A
  · have hn := affine_minimum_inner _ (weightedPoint_mem_affineSpan hz.1) hz.2
      _ (mem_affineSpan ℝ (show vertex a w e ∈ maintainedSet (vertex a w) A from ⟨e, he, rfl⟩))
    simp [he, hn]
  · have hg := projection_gap hw hz he
    have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
    constructor
    · intro h
      refine ⟨he, ?_⟩
      have hp : 0 < w ^ 2 * (threshold a A - a e) := by linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left hw2).mp hp)
    · rintro ⟨_, h⟩
      have hp := mul_pos hw2 (sub_pos.mpr h)
      linarith

end
end SPLP.RegularSimplex
