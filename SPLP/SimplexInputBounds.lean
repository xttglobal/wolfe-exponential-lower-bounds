/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexInputDenominator
import SPLP.SimplexOptimum

namespace SPLP.Simplex
noncomputable section

theorem massNat_succ (k : ℕ) : massNat (k+1)=massNat k+64^(k+1) :=
  Finset.sum_range_succ _ _

theorem massNat_le_power (k : ℕ) : massNat k ≤ 2^(6*k+1) := by
  induction k with
  | zero => norm_num [massNat]
  | succ k ih =>
    have he : 64^(k+1)=(2:ℕ)^(6*(k+1)) := by rw [pow_mul];norm_num
    rw [massNat_succ,he]
    have hle : (2:ℕ)^(6*k+1) ≤ 2^(6*(k+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := ih.trans hle
    rw [pow_succ]
    omega

theorem inputDenom_succ (k : ℕ) : inputDenom (k+1)=8*inputDenom k*massNat k := by
  simp only [inputDenom,pow_succ,Finset.prod_range_succ]
  ring

/-- The common denominator has the exact printed quadratic bit bound. -/
theorem inputDenom_le_power (k : ℕ) : inputDenom k ≤ 2^(3*k^2+k+1) := by
  induction k with
  | zero => norm_num [inputDenom]
  | succ k ih =>
    rw [inputDenom_succ]
    calc
      8*inputDenom k*massNat k  ≤  8*2^(3*k^2+k+1)*2^(6*k+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 ih) (massNat_le_power k)
      _ = 2^(3*(k+1)^2+(k+1)+1) := by
        rw [show (8:ℕ)=2^3 from rfl,← pow_add,← pow_add]
        congr 1
        ring

theorem height_le_one (j : ℕ) : height j ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))

theorem oscillation_exponent_mono {i j : ℕ} (hij : i ≤ j) :
    3*i^2-i+1 ≤ 3*j^2-j+1 := by
  have hi : i  ≤  i^2 := by nlinarith
  have hj : j ≤ j^2 := by nlinarith
  have hsq : i^2 ≤ j^2 := Nat.pow_le_pow_left hij 2
  have hgap : i^2+j ≤ j^2+i := by nlinarith
  omega

theorem oscillation_mono {i j : ℕ} (hij : i ≤ j) : oscillation i ≤ oscillation j :=
  pow_le_pow_right₀ (by norm_num) (oscillation_exponent_mono hij)

theorem oscillation_ge_two (j : ℕ) : 2 ≤ oscillation j := by
  have he : 1 ≤ 3*j^2-j+1 := by omega
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  simpa [oscillation] using h

theorem prefix_coordinate_le_one (k l : ℕ) (i : Coord k) :
    |prefixOptimum k l i| ≤ 1 := by
  rcases i with _ | ⟨j,t⟩
  · rw [prefixOptimum_none,abs_of_pos (a_pos l)]
    exact a_le_one l
  · rw [prefixOptimum_some]
    split_ifs with h
    · have h8 : (8:ℝ)^(j.val+1) ≤ 64^(j.val+1) := by gcongr;norm_num
      have hm : (64:ℝ)^(j.val+1) ≤ mass l := Finset.single_le_sum
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      rw [abs_of_nonneg (mul_nonneg (by positivity) (a_pos l).le)]
      change (8:ℝ)^(j.val+1)*(mass l)⁻¹ ≤ 1
      rw [← div_eq_mul_inv,div_le_one (mass_pos l)]
      exact h8.trans hm
    · norm_num

theorem single_coordinate_abs_le {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : ℝ) (i j : κ) : |EuclideanSpace.single i x j| ≤ |x| := by
  by_cases h : j=i <;> simp [PiLp.single_apply,h,abs_nonneg]

theorem p_coordinate_bound {k : ℕ} (j : Fin k) (i : Coord k) :
    |p j i| ≤ 4*oscillation (j.val+1) := by
  have hh : |height (j.val+1)| ≤ 1 := by rw [abs_of_pos (height_pos _)];exact height_le_one _
  have hM : 0 ≤ oscillation (j.val+1) := (by norm_num : (0:ℝ) ≤ 2).trans (oscillation_ge_two _)
  have hp : |(1/2:ℝ)*prefixOptimum k j.val i| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith [prefix_coordinate_le_one k j.val i]
  have h₀ := (single_coordinate_abs_le (height (j.val+1)) (some (j,0)) i).trans hh
  have h₂ := (single_coordinate_abs_le (height (j.val+1)) (some (j,2)) i).trans hh
  have h₁ := single_coordinate_abs_le (oscillation (j.val+1)) (some (j,1)) i
  rw [abs_of_nonneg hM] at h₁
  have ht : |p j i| ≤ |(1/2:ℝ)*prefixOptimum k j.val i|+
      |EuclideanSpace.single (some (j,0)) (height (j.val+1)) i|+
      |EuclideanSpace.single (some (j,1)) (oscillation (j.val+1)) i|+
      |EuclideanSpace.single (some (j,2)) (height (j.val+1)) i| := by
    simp only [p,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  nlinarith [oscillation_ge_two (j.val+1)]

theorem r_coordinate_bound {k : ℕ} (j : Fin k) (i : Coord k) :
    |r j i| ≤ 4*oscillation (j.val+1) := by
  have hh := height_le_one (j.val+1)
  have hM := oscillation_ge_two (j.val+1)
  have hM0 : 0 ≤ 4*oscillation (j.val+1) := by linarith
  by_cases h₀ : i=some (j,0)
  · subst i
    simp only [r,PiLp.add_apply,PiLp.single_apply,if_true,Option.some.injEq,Prod.mk.injEq,
      true_and,Fin.reduceEq,if_false,add_zero,abs_of_pos (height_pos _)]
    linarith
  · by_cases h₁ : i=some (j,1)
    · subst i
      simp [r,abs_of_nonneg hM0]
    · simp [r,h₀,h₁,hM0]

theorem s_coordinate_bound {k : ℕ} (j : Fin k) (i : Coord k) :
    |s j i| ≤ 4*oscillation (j.val+1) := by
  have hh := height_le_one (j.val+1)
  have hM := oscillation_ge_two (j.val+1)
  have hM0 : 0 ≤ 4*oscillation (j.val+1) := by linarith
  by_cases h₀ : i=some (j,0)
  · subst i
    simp only [s,PiLp.sub_apply,PiLp.single_apply,if_true,Option.some.injEq,Prod.mk.injEq,
      true_and,Fin.reduceEq,if_false,sub_zero,abs_of_pos (height_pos _)]
    linarith
  · by_cases h₁ : i=some (j,1)
    · subst i
      simp [s,abs_of_nonneg hM0]
    · simp [s,h₀,h₁,hM0]

/-- The exact reference-coordinate bound used in the manuscript. -/
theorem vertices_coordinate_bound (k : ℕ) (i j : Coord k) :
    |vertices k j i| ≤ (2:ℝ)^(3*k^2-k+3) := by
  have he : 4*oscillation k=(2:ℝ)^(3*k^2-k+3) := by
    rw [oscillation,show (4:ℝ)=2^2 by norm_num,← pow_add]
    congr 1
    omega
  rw [← he]
  rcases j with _ | ⟨j,t⟩
  · have h := single_coordinate_abs_le (1:ℝ) (none : Coord k) i
    have h1 : |(1:ℝ)| ≤ 4*oscillation k := by rw [abs_one];linarith [oscillation_ge_two k]
    exact h.trans h1
  · have hM : 4*oscillation (j.val+1) ≤ 4*oscillation k :=
      mul_le_mul_of_nonneg_left (oscillation_mono (by omega)) (by norm_num)
    fin_cases t
    · exact (p_coordinate_bound j i).trans hM
    · exact (r_coordinate_bound j i).trans hM
    · exact (s_coordinate_bound j i).trans hM

end
end SPLP.Simplex
