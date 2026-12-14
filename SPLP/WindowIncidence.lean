/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineResidual
import SPLP.CounterCorral
import Mathlib.LinearAlgebra.Matrix.Block

namespace SPLP.Window
noncomputable section
open Matrix
open scoped Classical
variable {κ : Type} [Fintype κ] [LinearOrder κ]

/-- The literal support rows of a window. Every row has its own index as
its maximum; no inverse, projection or positivity certificate is supplied. -/
structure Rows (κ : Type) [LinearOrder κ] where
  row : κ → Finset κ
  diagonal : ∀ j, j ∈ row j
  lower : ∀ j r, r ∈ row j → r ≤ j

namespace Rows

def matrix (F : Rows κ) : Matrix κ κ ℝ := fun j r => if r ∈ F.row j then 1 else 0

theorem det_matrix (F : Rows κ) : F.matrix.det = 1 := by
  have ht : F.matrix.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hn : j ∉ F.row i := fun h => (not_le_of_gt hij') (F.lower i j h)
    simp [matrix, hn]
  rw [Matrix.det_of_lowerTriangular F.matrix ht]
  simp [matrix, F.diagonal]

theorem unit_det (F : Rows κ) : IsUnit F.matrix.det := by rw [F.det_matrix]; exact isUnit_one

def gamma (F : Rows κ) : κ → ℝ := F.matrix⁻¹ *ᵥ (fun _ => 1)

/-- Backward substitution, represented by the proved inverse of the
unitriangular incidence matrix. -/
def solve (F : Rows κ) (q : κ → ℝ) : κ → ℝ := F.matrixᵀ⁻¹ *ᵥ q

theorem gamma_spec (F : Rows κ) : F.matrix *ᵥ F.gamma = fun _ => 1 := by
  rw [gamma, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ F.unit_det, Matrix.one_mulVec]

theorem solve_spec (F : Rows κ) (q : κ → ℝ) : F.matrixᵀ *ᵥ F.solve q = q := by
  rw [solve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by simpa using F.unit_det),
    Matrix.one_mulVec]

theorem solve_unique (F : Rows κ) (q z : κ → ℝ) (hz : F.matrixᵀ *ᵥ z = q) : z = F.solve q := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (show IsUnit F.matrixᵀ.det by simpa using F.unit_det))
  exact hz.trans (F.solve_spec q).symm

theorem gamma_row (F : Rows κ) (j : κ) : ∑ r ∈ F.row j, F.gamma r = 1 := by
  have h := congrFun F.gamma_spec j
  simpa [Matrix.mulVec, dotProduct, matrix] using h

theorem solve_column (F : Rows κ) (q : κ → ℝ) (r : κ) :
    (∑ j, if r ∈ F.row j then F.solve q j else 0) = q r := by
  have h := congrFun (F.solve_spec q) r
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matrix] using h

theorem solve_sum (F : Rows κ) (q : κ → ℝ) :
    (∑ j, F.solve q j) = ∑ r, F.gamma r * q r := by
  have h := Matrix.dotProduct_transpose_mulVec F.matrix F.gamma (F.solve q)
  rw [F.solve_spec, F.gamma_spec] at h
  simpa [dotProduct] using h.symm

theorem solve_add (F : Rows κ) (q z : κ → ℝ) : F.solve (q + z) = F.solve q + F.solve z := by
  exact Matrix.mulVec_add _ _ _

theorem solve_smul (F : Rows κ) (s : ℝ) (q : κ → ℝ) : F.solve (s • q) = s • F.solve q := by
  exact Matrix.mulVec_smul _ _ _

end Rows
end
end SPLP.Window
