/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.IntegerMinors
import SPLP.RationalHeight

namespace SPLP.Encoding
noncomputable section
open Matrix
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def castMatrix {ι : Type} (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := fun i j => (A i j : ℝ)

theorem castMatrix_det (A : Matrix κ κ ℤ) : (castMatrix A).det = (A.det : ℝ) := by
  exact ((Int.castRingHom ℝ).map_det A).symm

theorem castMatrix_cramer (A : Matrix κ κ ℤ) (b : κ → ℤ) (i : κ) :
    (castMatrix A).cramer (fun j => (b j : ℝ)) i = (A.cramer b i : ℝ) := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, ← castMatrix_det]
  congr 1
  ext j k
  by_cases h : k = i <;> simp [Matrix.updateCol, castMatrix, h]

/-- Cramer's formula for every real solution of an integer linear system,
with the integer determinant retained as the common denominator. -/
theorem integer_system_cramer (A : Matrix κ κ ℤ) (b : κ → ℤ) (hd : A.det ≠ 0)
    (u : κ → ℝ) (hu : castMatrix A *ᵥ u = fun i => (b i : ℝ)) :
    ∀ i, u i = (A.cramer b i : ℝ) / (A.det : ℝ) := by
  have hh := congrArg (fun v => (castMatrix A).adjugate *ᵥ v) hu
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.cramer_eq_adjugate_mulVec] at hh
  intro i
  have hi := congrFun hh i
  change (castMatrix A).det * u i = (castMatrix A).cramer (fun j => (b j : ℝ)) i at hi
  rw [castMatrix_det, castMatrix_cramer] at hi
  apply (eq_div_iff (show (A.det : ℝ) ≠ 0 by exact_mod_cast hd)).mpr
  simpa only [mul_comm] using hi

theorem integer_system_fractionBound (A : Matrix κ κ ℤ) (b : κ → ℤ) (hd : A.det ≠ 0)
    (K : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ K) (hb : ∀ i, (b i).natAbs ≤ K)
    (u : κ → ℝ) (hu : castMatrix A *ᵥ u = fun i => (b i : ℝ)) :
    ∀ i, FractionBound (u i) ((Fintype.card κ).factorial * K ^ Fintype.card κ) := by
  intro i
  rw [integer_system_cramer A b hd u hu i]
  exact fractionBound_of_int_den _ _ hd (cramer_natAbs_le A b K hA hb i) (det_natAbs_le A K hA)

end
end SPLP.Encoding
