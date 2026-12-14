/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexParameters
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace SPLP.Simplex
noncomputable section

/-- Base coordinate followed by the three coordinates of each level. -/
abbrev Coord (k : ℕ) := Option (Fin k × Fin 3)
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Coord k)

/-- The printed old optimum padded by zeroes to the current ambient dimension. -/
def prefixOptimum (k l : ℕ) : Space k := WithLp.toLp 2 fun i =>
  match i with
  | none => a l
  | some (j,t) => if t=0 ∧ j.val<l then (8:ℝ)^(j.val+1)*a l else 0

def optimum (k : ℕ) : Space k := prefixOptimum k k

def base (k : ℕ) : Space k := EuclideanSpace.single none 1

def p {k : ℕ} (j : Fin k) : Space k :=
  (1/2:ℝ) • prefixOptimum k j.val +
  EuclideanSpace.single (some (j,0)) (height (j.val+1)) +
  EuclideanSpace.single (some (j,1)) (oscillation (j.val+1)) +
  EuclideanSpace.single (some (j,2)) (height (j.val+1))

def r {k : ℕ} (j : Fin k) : Space k :=
  EuclideanSpace.single (some (j,0)) (height (j.val+1)) +
  EuclideanSpace.single (some (j,1)) (4*oscillation (j.val+1))

def s {k : ℕ} (j : Fin k) : Space k :=
  EuclideanSpace.single (some (j,0)) (height (j.val+1)) -
  EuclideanSpace.single (some (j,1)) (4*oscillation (j.val+1))

/-- The complete printed family, indexed by v0 followed by (p_j,r_j,s_j). -/
def vertices (k : ℕ) : Coord k → Space k
  | none => base k
  | some (j,t) => ![p j,r j,s j] t

theorem coord_card (k : ℕ) : Fintype.card (Coord k) = 3*k+1 := by
  simp [Coord,mul_comm]

@[simp] theorem prefixOptimum_none (k l : ℕ) : prefixOptimum k l none = a l := rfl
@[simp] theorem prefixOptimum_some (k l : ℕ) (j : Fin k) (t : Fin 3) :
    prefixOptimum k l (some (j,t)) =
      if t=0 ∧ j.val<l then (8:ℝ)^(j.val+1)*a l else 0 := rfl

@[simp] theorem optimum_none (k : ℕ) : optimum k none = a k := rfl
@[simp] theorem optimum_some (k : ℕ) (j : Fin k) (t : Fin 3) :
    optimum k (some (j,t)) = if t=0 then (8:ℝ)^(j.val+1)*a k else 0 := by
  simp [optimum,j.isLt]

@[simp] theorem vertices_none (k : ℕ) : vertices k none = base k := rfl
@[simp] theorem vertices_p {k : ℕ} (j : Fin k) : vertices k (some (j,0)) = p j := rfl
@[simp] theorem vertices_r {k : ℕ} (j : Fin k) : vertices k (some (j,1)) = r j := rfl
@[simp] theorem vertices_s {k : ℕ} (j : Fin k) : vertices k (some (j,2)) = s j := rfl

/-- Exact private-coordinate isolation of each p_j. -/
theorem vertices_private {k : ℕ} (j : Fin k) (i : Coord k) :
    vertices k i (some (j,2)) = if i=some (j,0) then height (j.val+1) else 0 := by
  rcases i with _ | ⟨l,t⟩
  · simp [vertices,base]
  · fin_cases t <;> by_cases hl : l=j <;>
      simp_all [vertices,p,r,s,prefixOptimum]

/-- Every reference vector is independent, not just the terminal support. -/
theorem vertices_linearIndependent (k : ℕ) : LinearIndependent ℝ (vertices k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hp (j : Fin k) : w (some (j,0))=0 := by
    have h := congrArg (fun v : Space k => v (some (j,2))) hw
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,vertices_private,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,PiLp.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right (height_pos _).ne'
  have hr (j : Fin k) : w (some (j,1))=0 ∧ w (some (j,2))=0 := by
    have h₀ := congrArg (fun v : Space k => v (some (j,0))) hw
    have h₁ := congrArg (fun v : Space k => v (some (j,1))) hw
    simp only [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,vertices_p,
      vertices_r,vertices_s,hp,PiLp.zero_apply,vertices_none] at h₀ h₁
    simp [base,r,s,Pi.single_apply,Finset.sum_add_distrib,mul_ite,neg_ite,eq_comm] at h₀ h₁
    have hh := height_pos (j.val+1)
    have hM : 0 < oscillation (j.val+1) := by unfold oscillation;positivity
    have he₀ : (w (some (j,1))+w (some (j,2))) * height (j.val+1)=0 := by nlinarith only [h₀]
    have he₁ : (w (some (j,1))-w (some (j,2))) * oscillation (j.val+1)=0 := by nlinarith only [h₁]
    have hz₀ := (mul_eq_zero.mp he₀).resolve_right hh.ne'
    have hz₁ := (mul_eq_zero.mp he₁).resolve_right hM.ne'
    constructor <;> linarith
  have hb := congrArg (fun v : Space k => v none) hw
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,vertices_p,
    vertices_r,vertices_s,hp,fun j => (hr j).1,fun j => (hr j).2,
    PiLp.zero_apply,vertices_none] at hb
  have hw0 : w none=0 := by simpa [base] using hb
  intro i
  rcases i with _ | ⟨j,t⟩
  · exact hw0
  · fin_cases t
    · exact hp j
    · exact (hr j).1
    · exact (hr j).2

end
end SPLP.Simplex
