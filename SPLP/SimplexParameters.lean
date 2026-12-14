/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace SPLP.Simplex
noncomputable section

/-- The denominator of the printed terminal norm. -/
def mass (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k+1), (64 : ℝ)^i

def a (k : ℕ) : ℝ := (mass k)⁻¹

def height (j : ℕ) : ℝ := ((8 : ℝ)^j)⁻¹

def oscillation (j : ℕ) : ℝ := (2 : ℝ)^(3*j^2-j+1)

@[simp] theorem mass_zero : mass 0 = 1 := by norm_num [mass]
@[simp] theorem a_zero : a 0 = 1 := by norm_num [a]

theorem mass_succ (k : ℕ) : mass (k+1) = mass k + (64 : ℝ)^(k+1) := by
  exact Finset.sum_range_succ _ _

theorem mass_ge_one (k : ℕ) : 1 ≤ mass k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mass_succ]
    have hp : (0:ℝ) ≤ 64^(k+1) := by positivity
    linarith

theorem mass_pos (k : ℕ) : 0 < mass k := lt_of_lt_of_le (by norm_num) (mass_ge_one k)

theorem a_pos (k : ℕ) : 0 < a k := inv_pos.mpr (mass_pos k)

theorem a_le_one (k : ℕ) : a k ≤ 1 := by
  exact inv_le_one_of_one_le₀ (mass_ge_one k)

theorem a_mul_mass (k : ℕ) : a k * mass k = 1 := inv_mul_cancel₀ (mass_pos k).ne'

theorem mass_geometric (k : ℕ) : 63*mass k = (64 : ℝ)^(k+1)-1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [mass_succ]
    rw [show (64:ℝ)^(k+1+1) = 64^(k+1)*64 from pow_succ _ _]
    nlinarith

theorem height_pos (j : ℕ) : 0 < height j := by unfold height;positivity

theorem height_times_power (j : ℕ) : height j * (8 : ℝ)^j = 1 := by
  exact inv_mul_cancel₀ (by positivity)

theorem height_sq (j : ℕ) : (height j)^2 = ((64 : ℝ)^j)⁻¹ := by
  rw [height,inv_pow]
  congr 1
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
  norm_num

theorem height_printed (j : ℕ) : height j = ((2 : ℝ)^(3*j))⁻¹ := by
  rw [height,pow_mul]
  norm_num

/-- The exact parameter slack used in all three reset transitions. -/
theorem parameter_slack (j : ℕ) :
    0 < a j ∧ a j ≤ 1 ∧ (height (j+1))^2/a j < 1/63 ∧
      (1:ℝ)/63 < 1/16 ∧ 8 ≤ oscillation (j+1) := by
  have hp : 0 < (64 : ℝ)^(j+1) := by positivity
  have hg := mass_geometric j
  refine ⟨a_pos j,a_le_one j,?_,by norm_num,?_⟩
  · rw [height_sq,a,div_inv_eq_mul]
    have he : ((64 : ℝ)^(j+1))⁻¹ * mass j = mass j / (64 : ℝ)^(j+1) := by ring
    rw [he,div_lt_div_iff₀ hp (by norm_num : (0:ℝ)<63)]
    linarith
  · have hj : j+1 ≤ (j+1)^2 := by nlinarith
    have he : 3 ≤ 3*(j+1)^2-(j+1)+1 := by omega
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he
    norm_num [oscillation] at h ⊢
    exact h

/-- Normalization split between the base coordinate and the height blocks. -/
theorem mass_eq_one_add_sum (k : ℕ) :
    mass k = 1+∑ j : Fin k, (64 : ℝ)^(j.val+1) := by
  have hs : (∑ j : Fin k, (64:ℝ)^(j.val+1)) = ∑ j ∈ Finset.range k, (64:ℝ)^(j+1) :=
    Fin.sum_univ_eq_sum_range (fun j => (64:ℝ)^(j+1)) k
  rw [hs,mass,Finset.sum_range_succ']
  simp [add_comm]

end
end SPLP.Simplex
