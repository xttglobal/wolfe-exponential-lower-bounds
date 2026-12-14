/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissSolveBounds
import SPLP.ResetProjection

namespace SPLP.AffineGramSolver
noncomputable section
open Matrix Encoding

def differences {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : Matrix (Fin d) (Fin n) ℤ :=
  fun r j => P r (some j)-P r none

def target {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : Fin d → ℤ := fun r => -P r none

def coordinates {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : Fin n → ℚ :=
  Bareiss.solve ((differences P).transpose*differences P) ((differences P).transpose*ᵥtarget P)

def weights {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : Option (Fin n) → ℝ
  | none => 1-∑ j,(coordinates P j : ℝ)
  | some j => (coordinates P j : ℝ)

theorem differences_columns {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) :
    intColumns (differences P)=fun j => intColumns P (some j)-intColumns P none := by
  funext j
  ext r
  simp [intColumns,differences,Int.cast_sub]

theorem target_vector {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) :
    intVector (target P)= -intColumns P none := by
  ext r
  simp [intVector,target,intColumns]

theorem differences_independent {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) : LinearIndependent ℝ (intColumns (differences P)) := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ (intColumns P) none).mp hP
  let e : Fin n → {j : Option (Fin n) // j≠none} := fun j => ⟨some j,by simp⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Option.some.inj (congrArg Subtype.val hij)
  have hc := h.comp e he
  rw [differences_columns]
  convert hc using 1 <;> rfl

theorem weights_sum {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : ∑ j,weights P j=1 := by
  rw [Fintype.sum_option]
  simp only [weights]
  ring

theorem weights_point {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) :
    ∑ j,weights P j • intColumns P j=
      intColumns P none+∑ j,(coordinates P j : ℝ) • intColumns (differences P) j := by
  rw [Fintype.sum_option,differences_columns]
  simp only [weights,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sub_smul,one_smul]
  abel

/-- The computed rational coordinates solve the actual difference-vector
normal equations of this affine projection, including a singleton family. -/
theorem coordinates_normal {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) :
    Matrix.gram ℝ (intColumns (differences P))*ᵥ(fun j => (coordinates P j : ℝ))=
      fun j => inner ℝ (intColumns (differences P) j) (-intColumns P none) := by
  have hpos := Matrix.posDef_gram_of_linearIndependent (differences_independent P hP)
  rw [← cast_integerGram] at hpos
  have h := Bareiss.solve_real_equation ((differences P).transpose*differences P)
    ((differences P).transpose*ᵥtarget P) hpos
  rw [cast_integerGram,cast_integerRhs,target_vector] at h
  exact h

/-- The stated fraction-free Gram solver followed by rational back
substitution computes the affine minimizer required by Wolfe's minor loop. -/
theorem projection {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) :
    AffineProjectionOn (intColumns P) Finset.univ (weights P) := by
  apply (Simplex.Reset.affine_projection_of_stationarity (intColumns P) (weights P) (weights_sum P)
    (inner ℝ (intColumns P none) (∑ j,weights P j • intColumns P j)) _).1
  intro j
  cases j with
  | none => rfl
  | some j =>
    have hn := congrFun (coordinates_normal P hP) j
    change (∑ i,inner ℝ (intColumns (differences P) j) (intColumns (differences P) i)*
      (coordinates P i : ℝ))=inner ℝ (intColumns (differences P) j) (-intColumns P none) at hn
    rw [inner_neg_right] at hn
    have hz : inner ℝ (intColumns (differences P) j) (∑ i,weights P i • intColumns P i)=0 := by
      rw [weights_point,inner_add_right,inner_sum]
      simp only [inner_smul_right] 
      simp_rw [mul_comm] at hn
      rw [hn]
      ring
    rw [differences_columns,inner_sub_left] at hz
    exact sub_eq_zero.mp hz

end
end SPLP.AffineGramSolver
