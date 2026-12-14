/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CramerEncoding
import SPLP.CommonFractions
import SPLP.AffineLift

namespace SPLP.Encoding
noncomputable section
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem normal_of_line_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y d : E) (hmin : ∀ t : ℝ, ‖y‖ ≤ ‖t • d + y‖) : inner ℝ d y = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  have hD : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  let t := -inner ℝ d y / ‖d‖ ^ 2
  have hsq : ‖y‖ ^ 2 ≤ ‖t • d + y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin t)
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at hsq
  have heq : (t ^ 2 * ‖d‖ ^ 2 + 2 * (t * inner ℝ d y)) * ‖d‖ ^ 2 = -(inner ℝ d y) ^ 2 := by
    dsimp [t]
    field_simp
    ring
  have hh := mul_nonneg (by linarith : 0 ≤ t ^ 2 * ‖d‖ ^ 2 + 2 * (t * inner ℝ d y)) hD.le
  rw [heq] at hh
  nlinarith [sq_nonneg (inner ℝ d y)]

omit [Fintype ι] in
/-- Normal equations follow from the minimization problem for every
unconstrained least-squares minimizer. -/
theorem leastSquares_normal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : κ → E) (target : E) (u : κ → ℝ)
    (hmin : ∀ w : κ → ℝ, ‖(∑ i, u i • p i) - target‖ ≤ ‖(∑ i, w i • p i) - target‖) :
    Matrix.gram ℝ p *ᵥ u = fun j => inner ℝ (p j) target := by
  have hn (j : κ) : inner ℝ (p j) ((∑ i, u i • p i) - target) = 0 := by
    apply normal_of_line_minimum
    intro t
    have hh := hmin (fun i => u i + if i = j then t else 0)
    have heq : (∑ i, (u i + if i = j then t else 0) • p i) - target =
        t • p j + ((∑ i, u i • p i) - target) := by
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      abel
    rwa [heq] at hh
  ext j
  have h := hn j
  rw [inner_sub_right, inner_sum] at h
  simp only [inner_smul_right] at h
  change (∑ i, inner ℝ (p j) (p i) * u i) = inner ℝ (p j) target
  simpa only [mul_comm] using sub_eq_zero.mp h

def intColumns (A : Matrix ι κ ℤ) : κ → EuclideanSpace ℝ ι :=
  fun j => WithLp.toLp 2 (fun i => (A i j : ℝ))

def intVector (b : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (b i : ℝ))

omit [Fintype κ] [DecidableEq κ] in
theorem cast_integerGram (A : Matrix ι κ ℤ) : castMatrix (A.transpose * A) = Matrix.gram ℝ (intColumns A) := by
  ext i j
  simp only [castMatrix, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
    Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intColumns]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem cast_integerRhs (A : Matrix ι κ ℤ) (b : ι → ℤ) :
    (fun j => ((A.transpose *ᵥ b) j : ℝ)) = fun j => inner ℝ (intColumns A j) (intVector b) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intColumns, intVector]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem integerGram_det_pos (A : Matrix ι κ ℤ) (hp : LinearIndependent ℝ (intColumns A)) :
    0 < (A.transpose * A).det := by
  have h := (Matrix.posDef_gram_of_linearIndependent hp).det_pos
  rw [← cast_integerGram, castMatrix_det] at h
  exact_mod_cast h

/-- Every least-squares minimizer on independent integer columns has
bounded Cramer fractions with one common integer determinant denominator. -/
theorem integer_leastSquares_encoding (A : Matrix ι κ ℤ) (b : ι → ℤ) (H : ℕ)
    (hp : LinearIndependent ℝ (intColumns A))
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H)
    (u : κ → ℝ) (hmin : ∀ w : κ → ℝ,
      ‖(∑ i, u i • intColumns A i) - intVector b‖ ≤ ‖(∑ i, w i • intColumns A i) - intVector b‖) :
    0 < (A.transpose * A).det ∧
    (∀ i, u i = ((A.transpose * A).cramer (A.transpose *ᵥ b) i : ℝ) / ((A.transpose * A).det : ℝ)) ∧
    (∀ i, FractionBound (u i)
      ((Fintype.card κ).factorial * (Fintype.card ι * H ^ 2) ^ Fintype.card κ)) := by
  have hpos := integerGram_det_pos A hp
  have hnormal := leastSquares_normal (intColumns A) (intVector b) u hmin
  rw [← cast_integerGram, ← cast_integerRhs] at hnormal
  have hheight := normalSystem_height A b H hA hb
  exact ⟨hpos, integer_system_cramer _ _ hpos.ne' u hnormal,
    integer_system_fractionBound _ _ hpos.ne' _ hheight.1 hheight.2 u hnormal⟩

theorem integer_leastSquares_common (A : Matrix ι κ ℤ) (b : ι → ℤ) (H : ℕ)
    (hp : LinearIndependent ℝ (intColumns A))
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H)
    (u : κ → ℝ) (hmin : ∀ w : κ → ℝ,
      ‖(∑ i, u i • intColumns A i) - intVector b‖ ≤ ‖(∑ i, w i • intColumns A i) - intVector b‖) :
    CommonFractionBound u ((Fintype.card κ).factorial * (Fintype.card ι * H ^ 2) ^ Fintype.card κ) := by
  have he := integer_leastSquares_encoding A b H hp hA hb u hmin
  have hm := normalSystem_minors A b H hA hb
  rw [funext he.2.1]
  exact CommonFractionBound.of_pos_int_den _ _ he.1 hm.2 hm.1

end
end SPLP.Encoding
