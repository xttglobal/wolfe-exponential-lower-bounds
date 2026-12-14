/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LeastSquaresEncoding
import SPLP.ProjectiveCorrection

namespace SPLP
noncomputable section

def LeastSquaresProjectionOn {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : κ → E) (b : E) (A : Finset κ) (u : κ → ℝ) : Prop :=
  ∀ w : κ → ℝ, ‖weightedPoint p A u - b‖ ≤ ‖weightedPoint p A w - b‖

theorem LeastSquaresProjectionOn.restrict {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq κ] {p : κ → E} {b : E} {A : Finset κ} {u : κ → ℝ}
    (h : LeastSquaresProjectionOn p b A u) :
    ∀ w : A → ℝ, ‖(∑ i : A, u i.val • p i.val) - b‖ ≤ ‖(∑ i : A, w i • p i.val) - b‖ := by
  intro w
  let w' : κ → ℝ := fun i => if hi : i ∈ A then w ⟨i, hi⟩ else 0
  have hh := h w'
  unfold weightedPoint at hh
  rw [← Finset.sum_attach, Finset.attach_eq_univ] at hh
  conv_rhs at hh => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  have he (i : A) : w' i.val = w i := dif_pos i.property
  simpa only [he] using hh

namespace Lift
variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

theorem projection_lifts_on (p : κ → EuclideanSpace ℝ ι) {A : Finset κ} {z : κ → ℝ}
    (hz : AffineProjectionOn p A z) :
    LeastSquaresProjectionOn (column ∘ p) target A (Projective.weights (scale (weightedPoint p A z)) z) := by
  have hs : (∑ i : A, z i.val) = 1 := by
    have h := hz.1
    rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
    exact h
  have hpoint : (∑ i : A, z i.val • p i.val) = weightedPoint p A z := by
    unfold weightedPoint
    conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  have hr : Set.range (fun i : A => p i.val) = maintainedSet p A := by
    ext x
    simp [maintainedSet]
  have h := affine_minimum_lifts (fun i : A => p i.val) (fun i : A => z i.val)
    hs hpoint (by simpa only [hr] using hz.2)
  intro w
  unfold weightedPoint
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  change ‖(∑ i : A, (scale (weightedPoint p A z) * z i.val) • column (p i.val)) - target‖ ≤ _
  rw [h.1, spanPoint_sub_target]
  exact h.2.1 (fun i : A => w i.val)

theorem normalized_leastSquares_projection [Fintype κ] [Nonempty κ]
    (p : κ → EuclideanSpace ℝ ι) (u : κ → ℝ)
    (hu : ∀ w : κ → ℝ,
      ‖(∑ i, u i • column (p i)) - target‖ ≤ ‖(∑ i, w i • column (p i)) - target‖) :
    0 < ∑ i, u i ∧
    (∑ i, u i / (∑ j, u j)) = 1 ∧
    (∀ v ∈ affineSpan ℝ (Set.range p),
      ‖∑ i, (u i / (∑ j, u j)) • p i‖ ≤ ‖v‖) := by
  let x := ∑ i, u i • p i
  let s := ∑ i, u i
  have hcomb : (∑ i, u i • column (p i)) = attach x s := by
    ext i
    cases i <;> simp [column, attach, x, s]
  have hn : ∀ i, inner ℝ (p i) x + s - 1 = 0 := by
    have hnormal := Encoding.leastSquares_normal (column ∘ p) target u hu
    intro i
    have hh := congrFun hnormal i
    change (∑ j, inner ℝ (column (p i)) (column (p j)) * u j) = inner ℝ (column (p i)) target at hh
    have he : inner ℝ (column (p i)) (∑ j, u j • column (p j)) = inner ℝ (column (p i)) target := by
      simpa only [inner_sum, inner_smul_right, mul_comm] using hh
    rw [hcomb] at he
    simp only [column, target, attach_inner, inner_zero_right, mul_one, zero_add, one_mul] at he
    linarith
  have hsEq : ‖x‖ ^ 2 + s ^ 2 = s := by
    have hn' : ∀ i, inner ℝ (p i) x = 1 - s := by intro i; linarith [hn i]
    have he : inner ℝ x x = s * (1 - s) := by
      calc
        inner ℝ x x = inner ℝ (∑ i, u i • p i) x := rfl
        _ = s * (1 - s) := by
          simp only [sum_inner, real_inner_smul_left, hn', ← Finset.sum_mul, s]
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith
  have hs0 : 0 ≤ s := by nlinarith [sq_nonneg ‖x‖, sq_nonneg s]
  have hs : 0 < s := by
    by_contra h
    have hsZ : s = 0 := by linarith
    have hx : x = 0 := norm_eq_zero.mp (by rw [hsZ] at hsEq; nlinarith [norm_nonneg x])
    have hh := hn (Classical.arbitrary κ)
    simp [hx, hsZ] at hh
  let w : κ → ℝ := fun i => u i / s
  let y := ∑ i, w i • p i
  have hsum : ∑ i, w i = 1 := by
    change (∑ i, u i / s) = 1
    rw [← Finset.sum_div]
    exact div_self hs.ne'
  have hy : y = s⁻¹ • x := by
    simp only [y, x, w, div_eq_mul_inv, Finset.smul_sum, smul_smul, mul_comm]
  have hySq : ‖y‖ ^ 2 = (1 - s) / s := by
    rw [hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have he : ‖x‖ ^ 2 = s * (1 - s) := by nlinarith [hsEq]
    rw [he]
    field_simp
  have hnY : ∀ i, inner ℝ (p i) y = ‖y‖ ^ 2 := by
    intro i
    rw [hySq, hy, inner_smul_right]
    have hh : inner ℝ (p i) x = 1 - s := by linarith [hn i]
    rw [hh]
    ring
  refine ⟨hs, hsum, ?_⟩
  intro v hv
  have hvY : inner ℝ v y = ‖y‖ ^ 2 := by
    obtain ⟨T, a, ha, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ (EuclideanSpace ℝ ι)).mp hv
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ha, sum_inner]
    simp only [real_inner_smul_left, hnY, ← Finset.sum_mul, ha, one_mul]
  have hb := norm_sq_add_distance_le hvY.ge
  change ‖y‖ ≤ ‖v‖
  nlinarith [sq_nonneg ‖v - y‖, norm_nonneg v, norm_nonneg y]

theorem projection_normalizes_on (p : κ → EuclideanSpace ℝ ι) {A : Finset κ} (hA : A.Nonempty)
    {u : κ → ℝ} (hu : LeastSquaresProjectionOn (column ∘ p) target A u) :
    0 < ∑ i ∈ A, u i ∧ AffineProjectionOn p A (fun i => u i / (∑ j ∈ A, u j)) := by
  letI : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have h := normalized_leastSquares_projection (fun i : A => p i.val) (fun i : A => u i.val) hu.restrict
  have hs : (∑ i : A, u i.val) = ∑ i ∈ A, u i := by
    conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  have hr : Set.range (fun i : A => p i.val) = maintainedSet p A := by
    ext x
    simp [maintainedSet]
  rw [hs, hr] at h
  refine ⟨h.1, ?_, ?_⟩
  · have hh := h.2.1
    rw [← Finset.sum_attach, Finset.attach_eq_univ]
    exact hh
  · unfold weightedPoint
    rw [← Finset.sum_attach, Finset.attach_eq_univ]
    exact h.2.2

end Lift
end
end SPLP
