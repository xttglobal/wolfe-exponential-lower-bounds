/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexIntegerInput
import SPLP.SimplexNNLSInitialization

namespace SPLP.Simplex
noncomputable section

theorem lifted_dimension_le_power (k : ℕ) : 3*k+2 ≤ 2^(2*k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      3*(k+1)+2  ≤  4*(3*k+2) := by omega
      _  ≤  4*2^(2*k+1) := Nat.mul_le_mul_left 4 ih
      _ = 2^(2*(k+1)+1) := by
        rw [show (4:ℕ)=2^2 from rfl,← pow_add]
        congr 1
        omega

/-- A stronger cubic bound implies the manuscript's displayed minor gap;
the estimate includes the lifted dimension and the full column count. -/
theorem simplex_minor_denominator_bound (k : ℕ) :
    inputDenom k^2*Encoding.minorBound (3*k+2) (3*k+1) (inputHeight k) ≤ 2^(64*(k+1)^3) := by
  have hm := lifted_dimension_le_power k
  have hn : (3*k+1).factorial ≤ (2^(2*k+1))^(3*k+1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have hprod : inputDenom k^2*Encoding.minorBound (3*k+2) (3*k+1) (inputHeight k) ≤ 
      (2^(3*k^2+k+1))^2*((2^(2*k+1))^(3*k+1)*
        (2^(2*k+1)*(2^(6*k^2+4))^2)^(3*k+1)) := by
    unfold Encoding.minorBound inputHeight
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (inputDenom_le_power k) 2)
      (Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _))
  apply hprod.trans
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [sq_nonneg (k : ℤ)]

/-- At every actual nonempty unscaled least-squares projection, each
nonzero gradient has at least the printed separation from zero. -/
theorem unscaled_projection_gradient_gap (k : ℕ) (A : Finset (Coord k)) (hA : A.Nonempty)
    (w : Coord k → ℝ) (hw : LeastSquaresProjectionOn (Lift.column ∘ vertices k) Lift.target A w)
    (i : Coord k)
    (hi : inner ℝ (Lift.column (vertices k i))
      (weightedPoint (Lift.column ∘ vertices k) A w-Lift.target)≠0) :
    1/(2:ℝ)^(64*(k+1)^3) ≤ |inner ℝ (Lift.column (vertices k i))
      (weightedPoint (Lift.column ∘ vertices k) A w-Lift.target)| := by
  have h := (Encoding.input_minor_bounds (Lift.column ∘ vertices k) Lift.target
    (inputDenom_pos k) (inputHeight_pos k) (Lift.columns_independent (vertices k)
      (vertices_linearIndependent k).affineIndependent) (simplex_common_integer_input k)
      A hA (fun j : A => w j.val) hw.restrict).2.2 i
  have hpoint : (∑ j : A,w j.val • (Lift.column ∘ vertices k) j.val)=
      weightedPoint (Lift.column ∘ vertices k) A w := by
    exact Finset.sum_coe_sort A (fun j => w j • (Lift.column ∘ vertices k) j)
  rw [hpoint] at h
  have hgap := h hi
  have hd : (0:ℝ)<(inputDenom k : ℝ)^2*
      Encoding.minorBound (Fintype.card (Option (Coord k))) (Fintype.card (Coord k)) (inputHeight k) := by
    unfold Encoding.minorBound
    have hm : 0<Fintype.card (Option (Coord k)) := Fintype.card_pos
    have hH := inputHeight_pos k
    have hD := inputDenom_pos k
    positivity
  have hbound : (inputDenom k : ℝ)^2*
      Encoding.minorBound (Fintype.card (Option (Coord k))) (Fintype.card (Coord k)) (inputHeight k) ≤ 
        (2:ℝ)^(64*(k+1)^3) := by
    have hm : Fintype.card (Option (Coord k))=3*k+2 := by
      rw [Fintype.card_option,coord_card]
    rw [hm,coord_card]
    exact_mod_cast simplex_minor_denominator_bound k
  exact (one_div_le_one_div_of_le hd hbound).trans hgap

end
end SPLP.Simplex
