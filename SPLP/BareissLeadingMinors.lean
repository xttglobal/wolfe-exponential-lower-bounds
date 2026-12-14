/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissInteger

namespace SPLP.Bareiss
noncomputable section
open Matrix

def leading (A : ℕ → ℕ → ℤ) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => A i.val j.val

def entry (A : ℕ → ℕ → ℤ) (k i j : ℕ) : ℤ :=
  (border (leading A k) (fun r => A r.val j) (fun c => A i c.val) (A i j)).det

theorem leading_zero (A : ℕ → ℕ → ℤ) : (leading A 0).det=1 := by
  simp

theorem entry_zero (A : ℕ → ℕ → ℤ) (i j : ℕ) : entry A 0 i j=A i j := by
  have he : border (leading A 0) (fun r => A r.val j) (fun c => A i c.val) (A i j)=
      fromBlocks (leading A 0) 0 0 (fun _ _ : Fin 1 => A i j) := by
    ext r c
    rcases r with r | r
    · exact Fin.elim0 r
    · rcases c with c | c
      · exact Fin.elim0 c
      · rfl
  unfold entry
  rw [he,det_fromBlocks_zero₂₁,leading_zero,one_mul,det_fin_one]

theorem leading_succ (A : ℕ → ℕ → ℤ) (k : ℕ) : (leading A (k+1)).det=entry A k k k := by
  have he : (leading A (k+1)).submatrix finSumFinEquiv finSumFinEquiv=
      border (leading A k) (fun r => A r.val k) (fun c => A k c.val) (A k k) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · rfl
    · have hc : c=0 := Subsingleton.elim _ _
      subst c;rfl
    · have hr : r=0 := Subsingleton.elim _ _
      subst r;rfl
    · have hr : r=0 := Subsingleton.elim _ _
      have hc : c=0 := Subsingleton.elim _ _
      subst r;subst c;rfl
  rw [← det_submatrix_equiv_self finSumFinEquiv,he]
  rfl

def doubleBorder (A : ℕ → ℕ → ℤ) (k i j : ℕ) :
    Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℤ :=
  fromBlocks (leading A k)
    (fun r c => A r.val (if c=0 then k else j))
    (fun r c => A (if r=0 then k else i) c.val)
    (fun r c => A (if r=0 then k else i) (if c=0 then k else j))

def nextBorderEquiv (k : ℕ) : (Fin k ⊕ Fin 2) ≃ (Fin (k+1) ⊕ Fin 1) :=
  ((Equiv.sumCongr (Equiv.refl (Fin k)) (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm).trans
    (Equiv.sumAssoc (Fin k) (Fin 1) (Fin 1)).symm).trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1)))

theorem nextBorderEquiv_left (k : ℕ) (r : Fin k) :
    nextBorderEquiv k (Sum.inl r)=Sum.inl r.castSucc := rfl

theorem nextBorderEquiv_zero (k : ℕ) :
    nextBorderEquiv k (Sum.inr 0)=Sum.inl (Fin.last k) := by
  simp [nextBorderEquiv,finSumFinEquiv,Fin.addCases]
  apply Fin.ext
  rfl

theorem nextBorderEquiv_one (k : ℕ) :
    nextBorderEquiv k (Sum.inr 1)=Sum.inr 0 := by
  simp [nextBorderEquiv,finSumFinEquiv,Fin.addCases]

theorem doubleBorder_det (A : ℕ → ℕ → ℤ) (k i j : ℕ) :
    (doubleBorder A k i j).det=entry A (k+1) i j := by
  let M := border (leading A (k+1)) (fun r => A r.val j) (fun c => A i c.val) (A i j)
  have he : M.submatrix (nextBorderEquiv k) (nextBorderEquiv k)=doubleBorder A k i j := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · rfl
    · fin_cases c <;> simp [Matrix.submatrix_apply,nextBorderEquiv_left,nextBorderEquiv_zero,
        nextBorderEquiv_one,M,border,doubleBorder,leading]
    · fin_cases r <;> simp [Matrix.submatrix_apply,nextBorderEquiv_left,nextBorderEquiv_zero,
        nextBorderEquiv_one,M,border,doubleBorder,leading]
    · fin_cases r <;> fin_cases c <;>
        simp [Matrix.submatrix_apply,nextBorderEquiv_zero,nextBorderEquiv_one,M,border,doubleBorder,leading]
  rw [← he,det_submatrix_equiv_self]
  rfl

/-- The exact minor invariant of consecutive fraction-free elimination
steps, including an arbitrary augmented column j. -/
theorem entry_recurrence (A : ℕ → ℕ → ℤ) (k i j : ℕ) (h : (leading A k).det≠0) :
    entry A k k k*entry A k i j-entry A k k j*entry A k i k=
      (leading A k).det*entry A (k+1) i j := by
  have hc := integer_condensation (leading A k) h
    (fun r c => A r.val (if c=0 then k else j))
    (fun r c => A (if r=0 then k else i) c.val)
    (fun r c => A (if r=0 then k else i) (if c=0 then k else j))
  simp only [ite_true,show ¬(1:Fin 2)=0 by decide,ite_false] at hc
  change entry A k k k*entry A k i j-entry A k k j*entry A k i k=
    (leading A k).det*(doubleBorder A k i j).det at hc
  rw [doubleBorder_det] at hc
  exact hc

theorem entry_update (A : ℕ → ℕ → ℤ) (k i j : ℕ) (h : (leading A k).det≠0) :
    update (leading A k).det (entry A k k k) (entry A k k j) (entry A k i k) (entry A k i j)=
      entry A (k+1) i j :=
  (update_eq_of_condensation h (entry_recurrence A k i j h)).2

end
end SPLP.Bareiss
