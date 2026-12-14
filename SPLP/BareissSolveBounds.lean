/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BackSubstitutionBounds

namespace SPLP.Bareiss
noncomputable section
open Matrix Encoding

theorem solve_real_equation {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) :
    castMatrix G *ᵥ(fun i => (solve G b i : ℝ))=fun i => (b i : ℝ) := by
  ext i
  have h := congrArg (fun q : ℚ => (q : ℝ)) (congrFun (solve_correct G b hG) i)
  simpa only [Matrix.mulVec,dotProduct,castMatrix,Matrix.map_apply,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_intCast] using h

/-- A nonrecursive Cramer bound for the output of the implemented solver.
The output is identified through its proved equation, not postulated. -/
theorem solve_fraction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (L : ℕ)
    (hmat : ∀ i j,(G i j).natAbs≤2^L) (hrhs : ∀ i,(b i).natAbs≤2^L) :
    ∀ i,FractionBound (solve G b i : ℝ) (2^((n+1)*(n+L))) := by
  have hd := hG.det_pos
  rw [← Int.cast_det] at hd
  have hdet : G.det≠0 := by exact_mod_cast hd.ne'
  have h := integer_system_fractionBound G b hdet (2^L) hmat hrhs _ (solve_real_equation G b hG)
  intro i
  have hi : FractionBound (solve G b i : ℝ) (n.factorial*(2^L)^n) := by simpa using h i
  exact hi.mono ((minor_bound_mono (show n≤n+1 by omega) (by have h:=Nat.two_pow_pos L;omega)).trans
    (minorHeight_two_pow n L))

theorem upper_fraction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (L : ℕ)
    (hmat : ∀ i j,(G i j).natAbs≤2^L) (hrhs : ∀ i,(b i).natAbs≤2^L) :
    (∀ i j,FractionBound (upper n (augment G b) i j : ℝ) (2^((n+1)*(n+L)))) ∧
      ∀ i,FractionBound (transformedRhs n (augment G b) i : ℝ) (2^((n+1)*(n+L))) := by
  have hp : ∀ k<n,(leading (augment G b) k).det≠0 :=
    fun k hk => (augment_leading_pos G b hG k hk.le).ne'
  have hb := (execute_bound n (augment G b) (2^L) (by have h:=Nat.two_pow_pos L;omega)
    (augment_bound G b _ hmat hrhs) hp n le_rfl).2
  have hentry (i : Fin n) (j : Fin (n+1)) :
      FractionBound (((execute n (augment G b) n).table i j : ℚ) : ℝ) (2^((n+1)*(n+L))) := by
    simpa only [Rat.cast_intCast] using FractionBound.integer ((execute n (augment G b) n).table i j)
      (by have h:=Nat.two_pow_pos ((n+1)*(n+L));omega) ((hb i j).trans (minorHeight_two_pow n L))
  refine ⟨?_,fun i => hentry i (Fin.last n)⟩
  intro i j
  unfold upper
  split_ifs
  · exact hentry _ _
  · simpa using FractionBound.nat_two_pow 0 ((n+1)*(n+L)) (Nat.zero_le _)

theorem solve_upper_equation {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) :
    upper n (augment G b)*ᵥsolve G b=transformedRhs n (augment G b) := by
  have hp : ∀ k<n,(leading (augment G b) k).det≠0 :=
    fun k hk => (augment_leading_pos G b hG k hk.le).ne'
  apply execute_preserves_solution n _ hp
  intro r hr
  have h := congrFun (solve_correct G b hG) ⟨r,hr⟩
  simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,augment,hr] using h

/-- All registers of the actual back-substitution run have a polynomial
bit bound derived solely from the integer input and positive definiteness. -/
theorem backSubstitution_register_bits {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (L : ℕ)
    (hmat : ∀ i j,(G i j).natAbs≤2^L) (hrhs : ∀ i,(b i).natAbs≤2^L)
    (t : ℕ) (ht : t≤n) (z : ℚ)
    (hz : BackSubstitution.Register (upper n (augment G b)) (transformedRhs n (augment G b)) t z) :
    rationalBits z≤4*(2*((n+1)*(n+L))+(n+1)*((n+1)*(n+L)+(n+1)*(n+L)+1)+1)+3 := by
  have hp : ∀ k<n,(leading (augment G b) k).det≠0 :=
    fun k hk => (augment_leading_pos G b hG k hk.le).ne'
  obtain ⟨hu,hb⟩ := upper_fraction G b hG L hmat hrhs
  apply BackSubstitution.register_bits _ _ (solve G b) _ _ (solve_upper_equation G b hG)
    ((n+1)*(n+L)) ((n+1)*(n+L)) hu hb (solve_fraction G b hG L hmat hrhs) t ht z hz
  · intro i j hij
    simp [upper,show ¬i.val≤j.val by omega]
  · intro i
    simp only [upper,le_refl,ite_true]
    rw [execute_diagonal n (augment G b) hp i]
    exact_mod_cast (augment_leading_pos G b hG (i.val+1) i.isLt).ne'

end
end SPLP.Bareiss
