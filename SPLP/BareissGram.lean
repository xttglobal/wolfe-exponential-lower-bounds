/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissCost
import SPLP.LeastSquaresEncoding
import Mathlib.Analysis.Matrix.PosDef

namespace SPLP.Bareiss
noncomputable section
open Matrix

/-- Zero-padded augmented system. The extra column is the actual right
hand side; values outside its finite rectangular domain are irrelevant. -/
def augment {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (i j : ℕ) : ℤ :=
  if hi : i<n then
    if hj : j<n then G ⟨i,hi⟩ ⟨j,hj⟩ else if j=n then b ⟨i,hi⟩ else 0
  else 0

theorem augment_leading_cast {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (k : ℕ) (hk : k≤n) :
    (leading (augment G b) k).map (Int.cast : ℤ → ℝ)=
      (G.map (Int.cast : ℤ → ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  have hi : i.val<n := lt_of_lt_of_le i.isLt hk
  have hj : j.val<n := lt_of_lt_of_le j.isLt hk
  simp only [Matrix.map_apply,leading,augment,dif_pos hi,dif_pos hj,Matrix.submatrix_apply]
  rfl

/-- Positive definiteness supplies every nonzero leading pivot needed
by the executable recurrence, rather than assuming a successful run. -/
theorem augment_leading_pos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (k : ℕ) (hk : k≤n) :
    0<(leading (augment G b) k).det := by
  have h := (hG.submatrix (Fin.castLE_injective hk)).det_pos
  rw [← augment_leading_cast G b k hk,← Int.cast_det] at h
  exact_mod_cast h

theorem augment_bound {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (H : ℕ) (hG : ∀ i j,(G i j).natAbs≤H) (hb : ∀ i,(b i).natAbs≤H) :
    ∀ i j,(augment G b i j).natAbs≤H := by
  intro i j
  unfold augment
  split_ifs with hi hj he
  · exact hG _ _
  · exact hb _
  · simp
  · simp

theorem gram_leading_pos {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℤ) (b : Fin n → ℤ)
    (hX : LinearIndependent ℝ (Encoding.intColumns X)) (k : ℕ) (hk : k≤n) :
    0<(leading (augment (X.transpose*X) b) k).det := by
  apply augment_leading_pos _ b _ k hk
  have h := Matrix.posDef_gram_of_linearIndependent hX
  rw [← Encoding.cast_integerGram] at h
  exact h

/-- Complete nonzero-pivot and retained-diagonal guarantee for the actual
fraction-free loop on an integer Gram system with an arbitrary right side. -/
theorem gram_execution {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℤ) (b : Fin n → ℤ)
    (hX : LinearIndependent ℝ (Encoding.intColumns X)) :
    (∀ k<n,(execute n (augment (X.transpose*X) b) k).previous≠0) ∧
      (∀ i : Fin n,0<(execute n (augment (X.transpose*X) b) n).table i ⟨i.val,by omega⟩) := by
  have hp : ∀ k<n,(leading (augment (X.transpose*X) b) k).det≠0 :=
    fun k hk => (gram_leading_pos X b hX k hk.le).ne'
  refine ⟨fun k hk => execute_divisor_ne_zero n _ hp k hk,?_⟩
  intro i
  rw [execute_diagonal n _ hp i]
  exact gram_leading_pos X b hX (i.val+1) i.isLt

/-- Register-length bound for an actual independent-column Gram solve.
The input bound includes the augmented right-hand side. -/
theorem gram_register_bits {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℤ) (b : Fin n → ℤ)
    (hX : LinearIndependent ℝ (Encoding.intColumns X)) (L : ℕ)
    (hG : ∀ i j,((X.transpose*X) i j).natAbs≤2^L) (hb : ∀ i,(b i).natAbs≤2^L)
    (k : Fin n) (i : Fin n) (j : Fin (n+1)) (hi : k.val< i.val) (hj : k.val< j.val)
    (x : ℤ) (hx : x∈updateRegisters (execute n (augment (X.transpose*X) b) k.val).previous
      ((execute n (augment (X.transpose*X) b) k.val).table k ⟨k.val,by omega⟩)
      ((execute n (augment (X.transpose*X) b) k.val).table k j)
      ((execute n (augment (X.transpose*X) b) k.val).table i ⟨k.val,by omega⟩)
      ((execute n (augment (X.transpose*X) b) k.val).table i j)) :
    Encoding.rationalBits (x : ℚ)≤2*(n+1)*(n+L)+4 :=
  execute_register_bits n _ L (augment_bound _ b _ hG hb)
    (fun k hk => (gram_leading_pos X b hX k hk.le).ne') k i j hi hj x hx

end
end SPLP.Bareiss
