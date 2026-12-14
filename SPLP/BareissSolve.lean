/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalBackSubstitution

namespace SPLP.Bareiss
noncomputable section
open Matrix

/-- The actual solver: a finite-table fraction-free elimination followed
by descending rational back substitution. Determinants occur only in proofs. -/
def solve {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) : Fin n → ℚ :=
  BackSubstitution.execute (upper n (augment G b)) (transformedRhs n (augment G b)) n

theorem solve_eq_solution {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (x : Fin n → ℚ)
    (hx : (G.map (Int.cast : ℤ → ℚ))*ᵥx=fun i => (b i : ℚ)) : solve G b=x := by
  let A := augment G b
  have hp : ∀ k<n,(leading A k).det≠0 := fun k hk => (augment_leading_pos G b hG k hk.le).ne'
  apply BackSubstitution.execute_eq_solution
  · intro i j hij
    simp [upper,show ¬i.val≤j.val by omega]
  · intro i
    simp only [upper,le_refl,ite_true]
    change ((execute n A n).table i ⟨i.val,by omega⟩ : ℚ)≠0
    rw [execute_diagonal n A hp i]
    exact_mod_cast (augment_leading_pos G b hG (i.val+1) i.isLt).ne'
  · apply execute_preserves_solution n A hp x
    intro r hr
    have h := congrFun hx ⟨r,hr⟩
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,A,augment,hr] using h

/-- Correctness is nonvacuous: positive definiteness supplies a solution,
and the implementation returns it and satisfies the original system. -/
theorem solve_correct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) :
    (G.map (Int.cast : ℤ → ℚ))*ᵥsolve G b=fun i => (b i : ℚ) := by
  have hdetR := hG.det_pos
  rw [← Int.cast_det] at hdetR
  have hdet : G.det≠0 := by exact_mod_cast hdetR.ne'
  have hdetQ : (G.map (Int.cast : ℤ → ℚ)).det≠0 := by rw [← Int.cast_det];exact_mod_cast hdet
  letI := (G.map (Int.cast : ℤ → ℚ)).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdetQ)
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_of_invertible (G.map (Int.cast : ℤ → ℚ))
    (fun i => (b i : ℚ))
  rw [solve_eq_solution G b hG x hx]
  exact hx

theorem gram_solve_correct {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℤ) (b : Fin n → ℤ)
    (hX : LinearIndependent ℝ (Encoding.intColumns X)) :
    ((X.transpose*X).map (Int.cast : ℤ → ℚ))*ᵥsolve (X.transpose*X) b=fun i => (b i : ℚ) := by
  apply solve_correct
  have h := Matrix.posDef_gram_of_linearIndependent hX
  rw [← Encoding.cast_integerGram] at h
  exact h

def solveOperations (n : ℕ) : ℕ := eliminationOperations n+BackSubstitution.operations n

theorem solveOperations_le (n : ℕ) : solveOperations n≤6*(n+1)^3 := by
  have he := eliminationOperations_le n
  have hb := BackSubstitution.operations_le n
  unfold solveOperations
  nlinarith

theorem cycleSolveOperations_le (n : ℕ) : (n+1)*solveOperations n≤6*(n+1)^4 := by
  have h := Nat.mul_le_mul_left (n+1) (solveOperations_le n)
  simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

end
end SPLP.Bareiss
