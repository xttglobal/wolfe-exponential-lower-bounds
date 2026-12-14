/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexInputBounds
import SPLP.InputMinors

namespace SPLP.Simplex
noncomputable section

/-- The printed integer height after clearing the common denominator. -/
def inputHeight (k : ℕ) : ℕ := 2^(6*k^2+4)

theorem inputHeight_pos (k : ℕ) : 0 < inputHeight k := by unfold inputHeight;positivity

theorem input_height_product (k : ℕ) :
    (inputDenom k : ℝ)*(2:ℝ)^(3*k^2-k+3) ≤ inputHeight k := by
  have hD : (inputDenom k : ℝ) ≤ (2:ℝ)^(3*k^2+k+1) := by exact_mod_cast inputDenom_le_power k
  calc
    _  ≤  (2:ℝ)^(3*k^2+k+1)*2^(3*k^2-k+3) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ = inputHeight k := by
      rw [← pow_add]
      have hk : k ≤ 3*k^2 := by nlinarith
      have he : (3*k^2+k+1)+(3*k^2-k+3)=6*k^2+4 := by omega
      rw [he,inputHeight]
      norm_cast

theorem lifted_coordinate_bound (k : ℕ) (i : Option (Coord k)) (j : Coord k) :
    |Lift.column (vertices k j) i| ≤ (2:ℝ)^(3*k^2-k+3) := by
  cases i with
  | none =>
    change |(1:ℝ)| ≤ _
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  | some i => exact vertices_coordinate_bound k i j

theorem target_coordinate_bound (k : ℕ) (i : Option (Coord k)) :
    |Lift.target (ι := Coord k) i| ≤ (2:ℝ)^(3*k^2-k+3) := by
  cases i with
  | none =>
    change |(1:ℝ)| ≤ _
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  | some i =>
    change |(0:ℝ)| ≤ (2:ℝ)^(3*k^2-k+3)
    rw [abs_zero]
    positivity

/-- The actual unscaled lifted input satisfies every numerator and target
height hypothesis of the integer-minor estimate with the printed D and H. -/
theorem simplex_common_integer_input (k : ℕ) :
    Encoding.CommonIntegerInput (Lift.column ∘ vertices k) Lift.target (inputDenom k) (inputHeight k) := by
  choose A hA using lifted_vertices_denominator k
  choose t ht using lifted_target_denominator k
  have bound (x : ℝ) (hx : |x| ≤ (2:ℝ)^(3*k^2-k+3)) (z : ℤ)
      (hz : (z : ℝ)=(inputDenom k : ℝ)*x) : z.natAbs ≤ inputHeight k := by
    have hb : (z.natAbs : ℝ) ≤ inputHeight k := by
      rw [Nat.cast_natAbs,Int.cast_abs,hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans (input_height_product k)
    exact_mod_cast hb
  exact ⟨A,t,fun i j => ⟨bound _ (lifted_coordinate_bound k i j) _ (hA i j),hA i j⟩,
    fun i => ⟨bound _ (target_coordinate_bound k i) _ (ht i),ht i⟩⟩

end
end SPLP.Simplex
