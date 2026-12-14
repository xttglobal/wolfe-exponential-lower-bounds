/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SPLP.IntegerMinors

namespace SPLP.Bareiss
noncomputable section
open Matrix
variable {m : Type} [Fintype m] [DecidableEq m]
variable {K : Type} [Field K]

/-- Append one row and column to the eliminated leading block. These
bordered determinants are the entries stored by fraction-free elimination. -/
def border {R : Type} (A : Matrix m m R) (u v : m → R) (d : R) :
    Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) R :=
  fromBlocks A (fun i _ => u i) (fun _ j => v j) (fun _ _ => d)

theorem border_det_schur (A : Matrix m m K) [Invertible A]
    {n : Type} (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K) (i j : n) :
    (border A (fun r => B r j) (fun c => C i c) (D i j)).det =
      A.det * (D-C*⅟A*B) i j := by
  simp only [border,det_fromBlocks₁₁,det_fin_one,Matrix.sub_apply,Matrix.mul_apply]

/-- The exact condensation identity underlying a Bareiss update. No
minor identity or exact-divisibility property is assumed as a premise. -/
theorem condensation (A : Matrix m m K) (hA : A.det≠0)
    (B : Matrix m (Fin 2) K) (C : Matrix (Fin 2) m K) (D : Matrix (Fin 2) (Fin 2) K) :
    (border A (fun r => B r 0) (fun c => C 0 c) (D 0 0)).det *
        (border A (fun r => B r 1) (fun c => C 1 c) (D 1 1)).det -
      (border A (fun r => B r 1) (fun c => C 0 c) (D 0 1)).det *
        (border A (fun r => B r 0) (fun c => C 1 c) (D 1 0)).det =
      A.det*(fromBlocks A B C D).det := by
  letI := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
  rw [border_det_schur A B C D 0 0,border_det_schur A B C D 1 1,
    border_det_schur A B C D 0 1,border_det_schur A B C D 1 0,
    det_fromBlocks₁₁,det_fin_two]
  ring

end
end SPLP.Bareiss
