/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissBorder

namespace SPLP.Bareiss
noncomputable section
open Matrix
variable {m : Type} [Fintype m] [DecidableEq m]

theorem integer_condensation (A : Matrix m m ℤ) (hA : A.det≠0)
    (B : Matrix m (Fin 2) ℤ) (C : Matrix (Fin 2) m ℤ) (D : Matrix (Fin 2) (Fin 2) ℤ) :
    (border A (fun r => B r 0) (fun c => C 0 c) (D 0 0)).det *
        (border A (fun r => B r 1) (fun c => C 1 c) (D 1 1)).det -
      (border A (fun r => B r 1) (fun c => C 0 c) (D 0 1)).det *
        (border A (fun r => B r 0) (fun c => C 1 c) (D 1 0)).det =
      A.det*(fromBlocks A B C D).det := by
  have hq : (A.map (Int.cast : ℤ → ℚ)).det≠0 := by
    rw [← Int.cast_det]
    exact_mod_cast hA
  have h := condensation (A.map (Int.cast : ℤ → ℚ)) hq (B.map Int.cast) (C.map Int.cast) (D.map Int.cast)
  have he : ∀ u v d, ((border A u v d).det : ℚ)=
      (border (A.map Int.cast) (fun r => (u r : ℚ)) (fun c => (v c : ℚ)) (d : ℚ)).det := by
    intro u v d
    rw [Int.cast_det]
    simp only [border,fromBlocks_map]
    rfl
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub,Int.cast_mul,he,Int.cast_det,fromBlocks_map]
  exact h

/-- A concrete fraction-free scalar update, evaluated over integers. -/
def update (previous pivot left right current : ℤ) : ℤ :=
  (pivot*current-left*right)/previous

theorem update_eq_of_condensation {previous pivot left right current next : ℤ}
    (hp : previous≠0) (h : pivot*current-left*right=previous*next) :
    previous ∣ pivot*current-left*right ∧ update previous pivot left right current=next := by
  refine ⟨⟨next,h⟩,?_⟩
  unfold update
  rw [h,Int.mul_ediv_cancel_left _ hp]

/-- Integer division in the actual update is exact and yields the enlarged
minor. This covers the augmented right-hand-side column as well. -/
theorem update_bordered (A : Matrix m m ℤ) (hA : A.det≠0)
    (B : Matrix m (Fin 2) ℤ) (C : Matrix (Fin 2) m ℤ) (D : Matrix (Fin 2) (Fin 2) ℤ) :
    update A.det
      (border A (fun r => B r 0) (fun c => C 0 c) (D 0 0)).det
      (border A (fun r => B r 1) (fun c => C 0 c) (D 0 1)).det
      (border A (fun r => B r 0) (fun c => C 1 c) (D 1 0)).det
      (border A (fun r => B r 1) (fun c => C 1 c) (D 1 1)).det =
      (fromBlocks A B C D).det :=
  (update_eq_of_condensation hA (integer_condensation A hA B C D)).2

end
end SPLP.Bareiss
