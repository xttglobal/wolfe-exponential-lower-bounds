/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissGram

namespace SPLP.Bareiss
noncomputable section
open Matrix

def borderColumn (A : ℕ → ℕ → ℤ) (k i j : ℕ) : (Fin k ⊕ Fin 1) → ℚ :=
  Sum.elim (fun r => (A r.val j : ℚ)) (fun _ => (A i j : ℚ))

def borderCore (A : ℕ → ℕ → ℤ) (k i : ℕ) :
    Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℚ :=
  border ((leading A k).map Int.cast) 0 (fun c => (A i c.val : ℚ)) 0

/-- Bordered entries are a linear function of the appended column.
Cramer's map is used only to prove this identity, never as solver code. -/
theorem entry_cramer (A : ℕ → ℕ → ℤ) (k i j : ℕ) :
    (entry A k i j : ℚ)=(borderCore A k i).cramer (borderColumn A k i j) (Sum.inr 0) := by
  rw [cramer_apply,entry,Int.cast_det]
  congr 1
  ext r c
  rcases r with r | r <;> rcases c with c | c
  · simp [borderCore,border,Matrix.updateCol,leading]
  · have hc : c=0 := Subsingleton.elim _ _
    subst c
    simp [borderCore,border,borderColumn,Matrix.updateCol]
  · simp [borderCore,border,Matrix.updateCol]
  · have hc : c=0 := Subsingleton.elim _ _
    subst c
    simp [borderCore,border,borderColumn,Matrix.updateCol]

theorem entry_old_column_zero (A : ℕ → ℕ → ℤ) (k i j : ℕ) (hj : j<k) :
    entry A k i j=0 := by
  apply Matrix.det_zero_of_column_eq (i := Sum.inl (⟨j,hj⟩ : Fin k)) (j := Sum.inr (0 : Fin 1))
    (by simp)
  intro r
  cases r <;> rfl

/-- Every original solution satisfies the bordered row equation after
eliminating k variables. No inverse or unproved row-operation premise is used. -/
theorem entry_equation (A : ℕ → ℕ → ℤ) (n k i : ℕ) (hk : k≤n) (hi : i<n)
    (x : Fin n → ℚ) (hx : ∀ r<n,∑ j : Fin n,(A r j.val : ℚ)*x j=(A r n : ℚ)) :
    ∑ j : Fin n,(entry A k i j.val : ℚ)*x j=(entry A k i n : ℚ) := by
  have hcol : (∑ j : Fin n,x j • borderColumn A k i j.val)=borderColumn A k i n := by
    funext r
    rcases r with r | r
    · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,borderColumn,Sum.elim_inl,mul_comm] using
        hx r.val (by omega)
    · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,borderColumn,Sum.elim_inr,mul_comm] using hx i hi
  have h := congrArg (fun v => (borderCore A k i).cramer v (Sum.inr 0)) hcol
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← entry_cramer] at h
  simpa only [mul_comm] using h

def upper (n : ℕ) (A : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i.val≤j.val then ((execute n A n).table i ⟨j.val,by omega⟩ : ℚ) else 0

def transformedRhs (n : ℕ) (A : ℕ → ℕ → ℤ) : Fin n → ℚ :=
  fun i => ((execute n A n).table i (Fin.last n) : ℚ)

/-- The retained upper triangle and augmented column satisfy the same
solution as the original system. This connects the executable loop to the
equations that rational back substitution must solve. -/
theorem execute_preserves_solution (n : ℕ) (A : ℕ → ℕ → ℤ)
    (hp : ∀ k<n,(leading A k).det≠0) (x : Fin n → ℚ)
    (hx : ∀ r<n,∑ j : Fin n,(A r j.val : ℚ)*x j=(A r n : ℚ)) :
    upper n A *ᵥ x=transformedRhs n A := by
  ext i
  rw [Matrix.mulVec,dotProduct]
  have hs : ∀ j : Fin n,upper n A i j*x j=(entry A i.val i.val j.val : ℚ)*x j := by
    intro j
    by_cases hij : i.val≤j.val
    · simp only [upper,if_pos hij,execute_upper n A hp i ⟨j.val,by omega⟩ hij]
    · rw [entry_old_column_zero A i.val i.val j.val (by omega)]
      simp [upper,hij]
  simp_rw [hs]
  have h := entry_equation A n i.val i.val i.isLt.le i.isLt x hx
  rw [h]
  simp only [transformedRhs,execute_upper n A hp i (Fin.last n) i.isLt.le,Fin.val_last]

end
end SPLP.Bareiss
