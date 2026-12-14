/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineGramSolver
import SPLP.BareissTrace

namespace SPLP.AffineGramSolver
noncomputable section
open Matrix Encoding

def gramSystem {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) :=
  (differences P).transpose*differences P

def rhsSystem {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) :=
  (differences P).transpose*ᵥtarget P

/-- Arithmetic registers used to construct the difference vectors and
their normal system. Arbitrary finite subsets include every partial sum. -/
inductive ConstructionRegister {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) : ℤ → Prop
  | difference (r : Fin d) (j : Fin n) : ConstructionRegister P (differences P r j)
  | target (r : Fin d) : ConstructionRegister P (target P r)
  | gramProduct (r : Fin d) (i j : Fin n) :
      ConstructionRegister P (differences P r i*differences P r j)
  | gramSum (S : Finset (Fin d)) (i j : Fin n) :
      ConstructionRegister P (∑ r∈S,differences P r i*differences P r j)
  | rhsProduct (r : Fin d) (i : Fin n) : ConstructionRegister P (differences P r i*target P r)
  | rhsSum (S : Finset (Fin d)) (i : Fin n) :
      ConstructionRegister P (∑ r∈S,differences P r i*target P r)

theorem differences_bound {d n H : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : ∀ r j,(P r j).natAbs≤H) : ∀ r j,(differences P r j).natAbs≤2*H := by
  intro r j
  exact (Int.natAbs_sub_le _ _).trans (by have h₁:=hP r (some j);have h₂:=hP r none;omega)

theorem target_bound {d n H : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : ∀ r j,(P r j).natAbs≤H) : ∀ r,(target P r).natAbs≤H := by
  intro r
  simpa only [target,Int.natAbs_neg] using hP r none

theorem construction_bound {d n H : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hH : 1≤H) (hP : ∀ r j,(P r j).natAbs≤H) (z : ℤ) (hz : ConstructionRegister P z) :
    z.natAbs≤4*(d+1)*H^2 := by
  have hd := differences_bound P hP
  have ht := target_bound P hP
  have hg (r : Fin d) (i j : Fin n) : (differences P r i*differences P r j).natAbs≤4*H^2 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (hd r i) (hd r j)).trans_eq (by ring)
  have hb (r : Fin d) (i : Fin n) : (differences P r i*target P r).natAbs≤4*H^2 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (hd r i) (ht r)).trans (by nlinarith)
  have hsum (f : Fin d → ℤ) (S : Finset (Fin d)) (hf : ∀ r,(f r).natAbs≤4*H^2) :
      (∑ r∈S,f r).natAbs≤4*(d+1)*H^2 := by
    have hc : S.card≤d := by simpa using S.card_le_univ
    calc
      _ ≤ ∑ r∈S,(f r).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _r∈S,4*H^2 := Finset.sum_le_sum (fun r _ => hf r)
      _ = S.card*(4*H^2) := by simp
      _ ≤ 4*(d+1)*H^2 := by nlinarith
  cases hz with
  | difference r j => exact (hd r j).trans (by nlinarith)
  | target r => exact (ht r).trans (by nlinarith)
  | gramProduct r i j => exact (hg r i j).trans (by nlinarith)
  | gramSum S i j => exact hsum _ S (fun r => hg r i j)
  | rhsProduct r i => exact (hb r i).trans (by nlinarith)
  | rhsSum S i => exact hsum _ S (fun r => hb r i)

def systemExponent (d L : ℕ) : ℕ := d+2*L+2

theorem construction_height (d L : ℕ) : 4*(d+1)*(2^L)^2≤2^(systemExponent d L) := by
  have hd : d+1≤2^d := by have h:=Nat.lt_two_pow_self (n:=d);omega
  calc
    _ ≤ 4*(2^d)*(2^L)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)
    _ = _ := by
      rw [← pow_mul,show L*2=2*L by omega]
      simp only [systemExponent,pow_add]
      ring

theorem construction_bits {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (L : ℕ)
    (hP : ∀ r j,(P r j).natAbs≤2^L) (z : ℤ) (hz : ConstructionRegister P z) :
    rationalBits (z : ℚ)≤systemExponent d L+3 := by
  have hb := (construction_bound P (by have h:=Nat.two_pow_pos L;omega) hP z hz).trans (construction_height d L)
  have h := log2_le_of_le_two_pow hb
  simpa only [rationalBits,Rat.num_intCast,Rat.den_intCast,show Nat.log2 1=0 from rfl,Nat.add_zero] using
    Nat.add_le_add_right h 3

theorem system_bound {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ) (L : ℕ)
    (hP : ∀ r j,(P r j).natAbs≤2^L) :
    (∀ i j,(gramSystem P i j).natAbs≤2^(systemExponent d L)) ∧
      ∀ i,(rhsSystem P i).natAbs≤2^(systemExponent d L) := by
  have h (z : ℤ) (hz : ConstructionRegister P z) : z.natAbs≤2^(systemExponent d L) :=
    (construction_bound P (by have h:=Nat.two_pow_pos L;omega) hP z hz).trans (construction_height d L)
  exact ⟨fun i j => h _ (.gramSum Finset.univ i j),fun i => h _ (.rhsSum Finset.univ i)⟩

theorem gramSystem_posDef {d n : ℕ} (P : Matrix (Fin d) (Option (Fin n)) ℤ)
    (hP : AffineIndependent ℝ (intColumns P)) :
    ((gramSystem P).map (Int.cast : ℤ → ℝ)).PosDef := by
  have h := Matrix.posDef_gram_of_linearIndependent (differences_independent P hP)
  rw [← cast_integerGram] at h
  exact h

end
end SPLP.AffineGramSolver
