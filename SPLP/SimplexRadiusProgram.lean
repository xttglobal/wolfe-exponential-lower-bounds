/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReferenceProgram

namespace SPLP.Simplex.Program
noncomputable section
open RationalProgram

def clearedColumnAbs (k : ℕ) (ij : Option (Coord k) × Coord k) : Expr :=
  .abs (.mul (denominator k) (lifted k ij.2 ij.1))
def clearedTargetAbs (k : ℕ) (i : Option (Coord k)) : Expr :=
  .abs (.mul (denominator k) (target k i))
def inputHeight (k : ℕ) : Expr :=
  .max .one (.max (Expr.maxFin Finset.univ (clearedColumnAbs k))
    (Expr.maxFin Finset.univ (clearedTargetAbs k)))
def minWeight (k : ℕ) : Expr := Expr.minFin Finset.univ (weight k)
def minorBound (k : ℕ) : Expr :=
  .mul (Expr.factorial (3*k+1))
    (Expr.pow (.mul (Expr.nat (3*k+2)) (Expr.pow (inputHeight k) 2)) (3*k+1))
def radius (k : ℕ) : Expr :=
  .mul (Expr.nat 2) (.add .one (.mul (Expr.nat (3*k+1)) (.div (minorBound k) (minWeight k))))

@[simp] theorem real_clearedColumnAbs (k : ℕ) (ij : Option (Coord k) × Coord k) :
    (clearedColumnAbs k ij).real=((clearedColumn k ij.1 ij.2).natAbs : ℝ) := by
  simp only [clearedColumnAbs,Expr.real_abs,Expr.real_mul,real_denominator,real_lifted,
    Nat.cast_natAbs,Int.cast_abs,clearedColumn_eq]
@[simp] theorem real_clearedTargetAbs (k : ℕ) (i : Option (Coord k)) :
    (clearedTargetAbs k i).real=((clearedTarget k i).natAbs : ℝ) := by
  simp only [clearedTargetAbs,Expr.real_abs,Expr.real_mul,real_denominator,real_target,
    Nat.cast_natAbs,Int.cast_abs,clearedTarget_eq]
@[simp] theorem real_inputHeight (k : ℕ) : (inputHeight k).real=(anchorHeight k : ℝ) := by
  rw [inputHeight,Expr.real_max,Expr.real_one,Expr.real_max,
    Expr.real_maxFin_nat _ _ _ (fun i _ => real_clearedColumnAbs k i),
    Expr.real_maxFin_nat _ _ _ (fun i _ => real_clearedTargetAbs k i)]
  simp only [anchorHeight,Nat.cast_max,Nat.cast_one]
@[simp] theorem real_minWeight (k : ℕ) : (minWeight k).real=anchorMinWeight k := by
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i => (weight k i).real) ≤ 1 := by
    simpa only [real_weight,nnlsWeight] using
      (Finset.inf'_le (fun i => (weight k i).real) (Finset.mem_univ (none : Coord k)))
  rw [minWeight,Expr.real_minFin_inf' _ Finset.univ_nonempty _ h1]
  simp only [real_weight,anchorMinWeight]
@[simp] theorem real_minorBound (k : ℕ) : (minorBound k).real=anchorMinorBound k := by
  simp [minorBound,anchorMinorBound]
@[simp] theorem real_radius (k : ℕ) : (radius k).real=anchorRadius k := by
  simp [radius,anchorRadius,anchorCoefficientBound]

theorem valid_clearedColumnAbs (k : ℕ) (ij : Option (Coord k) × Coord k) :
    (clearedColumnAbs k ij).Valid := ⟨valid_denominator _,valid_lifted _ _ _⟩
theorem valid_clearedTargetAbs (k : ℕ) (i : Option (Coord k)) :
    (clearedTargetAbs k i).Valid := ⟨valid_denominator _,valid_target _ _⟩
theorem valid_inputHeight (k : ℕ) : (inputHeight k).Valid :=
  ⟨trivial, (Expr.valid_fin _ _ (fun i _ => valid_clearedColumnAbs k i)).2.2.1,
    (Expr.valid_fin _ _ (fun i _ => valid_clearedTargetAbs k i)).2.2.1⟩
theorem valid_minWeight (k : ℕ) : (minWeight k).Valid :=
  (Expr.valid_fin _ _ (fun i _ => valid_weight k i)).2.2.2
theorem valid_minorBound (k : ℕ) : (minorBound k).Valid :=
  by
  refine ⟨Expr.valid_factorial _,?_⟩
  apply Expr.valid_pow
  exact ⟨Expr.valid_nat _,Expr.valid_pow (valid_inputHeight _) _⟩
theorem valid_radius (k : ℕ) : (radius k).Valid :=
  ⟨Expr.valid_nat _,trivial,Expr.valid_nat _,valid_minorBound _,valid_minWeight _,
    Expr.value_ne_zero (by rw [real_minWeight];exact (anchorMinWeight_pos k).ne')⟩

end
end SPLP.Simplex.Program
