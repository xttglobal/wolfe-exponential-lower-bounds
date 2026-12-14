/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexWeights
import SPLP.LiftScaling

namespace SPLP.Simplex
noncomputable section

def newPIndex (k : ℕ) : Coord (k+1) := some (Fin.last k,0)
def newRIndex (k : ℕ) : Coord (k+1) := some (Fin.last k,1)
def newSIndex (k : ℕ) : Coord (k+1) := some (Fin.last k,2)

/-- Every full-input vertex is an old padded vertex or one of the three new vertices. -/
theorem coord_old_or_new (k : ℕ) (i : Coord (k+1)) :
    (∃ j : Coord k,i=padIndex k j) ∨ i=newPIndex k ∨ i=newRIndex k ∨ i=newSIndex k := by
  rcases i with _ | ⟨j,t⟩
  · exact Or.inl ⟨none,rfl⟩
  · by_cases hj : j.val<k
    · left
      refine ⟨some (⟨j.val,hj⟩,t),?_⟩
      have he : (⟨j.val,hj⟩ : Fin k).castSucc=j := Fin.ext rfl
      simp only [padIndex,he]
    · have he : j=Fin.last k := Fin.ext (by simp;omega)
      subst j
      right
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- The actual gradient price on the full printed weighted NNLS input,
evaluated at the lifted reference iterate. -/
def nnlsPrice (k : ℕ) (y : Space k) (i : Coord k) : ℝ :=
  inner ℝ (nnlsWeight k i • Lift.column (vertices k i)) (Lift.spanPoint y-Lift.target)

theorem nnlsPrice_eq (k : ℕ) (y : Space k) (i : Coord k) :
    nnlsPrice k y i=nnlsWeight k i/(1+‖y‖^2)*(inner ℝ (vertices k i) y-‖y‖^2) := by
  rw [nnlsPrice,Lift.spanPoint_sub_target,real_inner_smul_left,Lift.column_residual]
  simp only [Lift.scale,div_eq_mul_inv,mul_assoc]

theorem nnlsPrice_nonneg (k : ℕ) (y : Space k) (i : Coord k)
    (hi : 0 ≤ inner ℝ (vertices k i) y-‖y‖^2) : 0≤nnlsPrice k y i := by
  rw [nnlsPrice_eq]
  exact mul_nonneg (div_pos (nnlsWeight_pos k i) (by positivity)).le hi

theorem nnlsPrice_neg (k : ℕ) (y : Space k) (i : Coord k)
    (hi : inner ℝ (vertices k i) y-‖y‖^2<0) : nnlsPrice k y i<0 := by
  rw [nnlsPrice_eq]
  exact mul_neg_of_pos_of_neg (div_pos (nnlsWeight_pos k i) (by positivity)) hi

end
end SPLP.Simplex
