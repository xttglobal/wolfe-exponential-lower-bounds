/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockVertices
import SPLP.CounterBox

/-! The actual star generator map, whose Gram matrix is `I + J`.
This is a different metric from the matching, not an affine scalar isometry. -/

namespace SPLP.Star
noncomputable section
variable {ι : Type} [Fintype ι]

abbrev Space (ι : Type) := EuclideanSpace ℝ (Option ι)

def total (x : EuclideanSpace ℝ ι) : ℝ := ∑ i, x i

def ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => 1)

/-- `Σ s_j (e_0 - e_j)`, with `none` the center and `some j` the leaves. -/
def embedding : EuclideanSpace ℝ ι →ₗ[ℝ] Space ι where
  toFun x := WithLp.toLp 2 (fun i => i.elim (total x) (fun j => -x j))
  map_add' x y := by
    ext i
    cases i <;> simp [total, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    ext i
    cases i <;> simp [total, Finset.mul_sum]

@[simp] theorem embedding_none (x : EuclideanSpace ℝ ι) : embedding x none = total x := rfl
@[simp] theorem embedding_some (x : EuclideanSpace ℝ ι) (j : ι) : embedding x (some j) = -x j := rfl

theorem embedding_injective : Function.Injective (embedding : EuclideanSpace ℝ ι → Space ι) := by
  intro x y h
  ext j
  have he := congrArg (fun v : Space ι => v (some j)) h
  simpa using he

theorem inner_embedding (x y : EuclideanSpace ℝ ι) :
    inner ℝ (embedding x) (embedding y) = inner ℝ x y + total x * total y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option,
    embedding_none, embedding_some, neg_mul_neg]
  ring

@[simp] theorem inner_ones (y : EuclideanSpace ℝ ι) : inner ℝ (ones : EuclideanSpace ℝ ι) y = total y := by
  simp [PiLp.inner_apply, RCLike.inner_apply, ones, total]

@[simp] theorem total_ones : total (ones : EuclideanSpace ℝ ι) = Fintype.card ι := by
  simp [total, ones]

@[simp] theorem norm_ones_sq : ‖(ones : EuclideanSpace ℝ ι)‖ ^ 2 = Fintype.card ι := by
  rw [← real_inner_self_eq_norm_sq, inner_ones, total_ones]

@[simp] theorem total_add (x y : EuclideanSpace ℝ ι) : total (x + y) = total x + total y := by
  simp [total, Finset.sum_add_distrib]

@[simp] theorem total_smul (a : ℝ) (x : EuclideanSpace ℝ ι) : total (a • x) = a * total x := by
  simp [total, Finset.mul_sum]

def factor (y : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card ι + 1 : ℝ) / (Fintype.card ι + 1 - ‖y‖ ^ 2)

/-- The star-coordinate minimizer corresponding to the Euclidean minimizer. -/
def transformedPoint (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  factor y • y + (1 - factor y) • ones

theorem factor_pos {y : EuclideanSpace ℝ ι} (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) :
    0 < factor y := by
  unfold factor
  have hr : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  apply div_pos <;> linarith

theorem factor_ge_one {y : EuclideanSpace ℝ ι} (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) :
    1 ≤ factor y := by
  have hd : 0 < (Fintype.card ι + 1 : ℝ) - ‖y‖ ^ 2 := by linarith
  rw [factor, le_div_iff₀ hd]
  nlinarith [sq_nonneg ‖y‖]

theorem factor_identity {y : EuclideanSpace ℝ ι} (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) :
    factor y * (Fintype.card ι + 1 - ‖y‖ ^ 2) = Fintype.card ι + 1 := by
  have hd : (Fintype.card ι + 1 : ℝ) - ‖y‖ ^ 2 ≠ 0 := by linarith
  exact div_mul_cancel₀ _ hd

theorem transformed_total {y : EuclideanSpace ℝ ι} (hs : total y = ‖y‖ ^ 2)
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) : total (transformedPoint y) = factor y - 1 := by
  rw [transformedPoint, total_add, total_smul, total_smul, total_ones, hs]
  nlinarith [factor_identity hη]

/-- Every residual, not only those indexed by current supports, is scaled
by the same positive factor under the rank-one metric change. -/
theorem residual_transfer {y : EuclideanSpace ℝ ι} (hs : total y = ‖y‖ ^ 2)
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) (v : EuclideanSpace ℝ ι) :
    inner ℝ (embedding v) (embedding (transformedPoint y)) = factor y * inner ℝ v y := by
  rw [inner_embedding, transformed_total hs hη]
  have hu : inner ℝ v (ones : EuclideanSpace ℝ ι) = total v := by
    rw [real_inner_comm, inner_ones]
  rw [transformedPoint, inner_add_right, inner_smul_right, inner_smul_right, hu]
  ring

/-- Coordinate form of the residual identity in the printed transfer lemma. -/
theorem transformed_price {y : EuclideanSpace ℝ ι} (hs : total y = ‖y‖ ^ 2)
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) (i : ι) :
    transformedPoint y i + total (transformedPoint y) = factor y * y i := by
  rw [transformed_total hs hη]
  change (factor y * y i + (1 - factor y) * 1) + (factor y - 1) = _
  ring

/-- The transformed squared norm is `θ η`, as used in the accuracy corollary. -/
theorem transformed_norm_sq {y : EuclideanSpace ℝ ι} (hs : total y = ‖y‖ ^ 2)
    (hη : ‖y‖ ^ 2 ≤ Fintype.card ι) :
    ‖embedding (transformedPoint y)‖ ^ 2 = factor y * ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, residual_transfer hs hη, transformedPoint,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_ones, hs,
    real_inner_self_eq_norm_sq]
  ring

end
end SPLP.Star
