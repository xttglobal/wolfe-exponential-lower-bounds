/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BareissSolve
import SPLP.FiniteSumEncoding

namespace SPLP.BackSubstitution
noncomputable section
open Encoding Matrix

theorem execute_prefix_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (t : ℕ) (ht : t≤ n) (i : Fin n) (hi : i.val< n-t) : execute U b t i=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htn : t< n := by omega
    simp only [execute,step,dif_pos htn]
    have hne : i≠(⟨n-(t+1),by omega⟩ : Fin n) := by
      intro h
      have he := congrArg Fin.val h
      change i.val=n-(t+1) at he
      omega
    rw [Function.update_of_ne hne]
    exact ih (by omega) (by omega)

/-- Arithmetic values in a materialized dot-product/back-substitution
loop. Any finite subset models a partial sum, so every summation order is covered. -/
inductive Register {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (t : ℕ) : ℚ → Prop
  | stored (i : Fin n) : Register U b t (execute U b t i)
  | product (i j : Fin n) : Register U b t (U i j*execute U b t j)
  | sum (i : Fin n) (S : Finset (Fin n)) : Register U b t (∑ j∈S,U i j*execute U b t j)
  | numerator (i : Fin n) (S : Finset (Fin n)) : Register U b t (b i-∑ j∈S,U i j*execute U b t j)
  | quotient (i : Fin n) : Register U b t (rowValue U b (execute U b t) i)

theorem execute_fraction {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0)
    (hx : U *ᵥ x=b) (B : ℕ) (hb : ∀ i,FractionBound (x i : ℝ) (2^B))
    (t : ℕ) (ht : t≤ n) (i : Fin n) : FractionBound (execute U b t i : ℝ) (2^B) := by
  by_cases hi : n-t≤ i.val
  · rw [execute_suffix U b x hU hdiag hx t ht i hi]
    exact hb i
  · rw [execute_prefix_zero U b t ht i (by omega)]
    simpa using FractionBound.nat_two_pow 0 B (Nat.zero_le _)

/-- Known small solution coordinates bound every computed suffix. This
prevents bit estimates from compounding across the descending row loop. -/
theorem register_fraction {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0) (hx : U *ᵥ x=b)
    (A B : ℕ) (hmat : ∀ i j,FractionBound (U i j : ℝ) (2^A))
    (hrhs : ∀ i,FractionBound (b i : ℝ) (2^A))
    (hsol : ∀ i,FractionBound (x i : ℝ) (2^B))
    (t : ℕ) (ht : t≤ n) (z : ℚ) (hz : Register U b t z) :
    FractionBound (z : ℝ) (2^(2*A+(n+1)*(A+B+1)+1)) := by
  have hv := execute_fraction U b x hU hdiag hx B hsol t ht
  have hp (i j : Fin n) : FractionBound ((U i j*execute U b t j : ℚ) : ℝ) (2^(A+B)) := by
    simpa only [Rat.cast_mul] using (hmat i j).mul_two_pow (hv j)
  have hs (i : Fin n) (S : Finset (Fin n)) :
      FractionBound ((∑ j∈S,U i j*execute U b t j : ℚ) : ℝ) (2^(n*(A+B+1))) := by
    have h := FractionBound.sum_two_pow S (fun j _ => hp i j)
    have hc : S.card≤ n := by simpa using S.card_le_univ
    simpa only [Rat.cast_sum] using h.mono_two_pow (Nat.mul_le_mul_right (A+B+1) hc)
  have hn (i : Fin n) (S : Finset (Fin n)) :
      FractionBound ((b i-∑ j∈S,U i j*execute U b t j : ℚ) : ℝ) (2^(A+n*(A+B+1)+1)) := by
    simpa only [Rat.cast_sub] using (hrhs i).sub_two_pow (hs i S)
  cases hz with
  | stored i => exact (hv i).mono_two_pow (by nlinarith)
  | product i j => exact (hp i j).mono_two_pow (by nlinarith)
  | sum i S => exact (hs i S).mono_two_pow (by nlinarith)
  | numerator i S => exact (hn i S).mono_two_pow (by nlinarith)
  | quotient i =>
    have hd : (U i i : ℝ)≠0 := by exact_mod_cast hdiag i
    have h := (hn i (Finset.univ.filter (fun j : Fin n => i.val< j.val))).div_two_pow (hmat i i) hd
    simpa only [rowValue,Rat.cast_div] using h.mono_two_pow (by nlinarith)

theorem register_bits {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ)
    (hU : ∀ i j,j.val< i.val → U i j=0) (hdiag : ∀ i,U i i≠0) (hx : U *ᵥ x=b)
    (A B : ℕ) (hmat : ∀ i j,FractionBound (U i j : ℝ) (2^A))
    (hrhs : ∀ i,FractionBound (b i : ℝ) (2^A))
    (hsol : ∀ i,FractionBound (x i : ℝ) (2^B))
    (t : ℕ) (ht : t≤ n) (z : ℚ) (hz : Register U b t z) :
    rationalBits z≤4*(2*A+(n+1)*(A+B+1)+1)+3 := by
  obtain ⟨q,hq,hb⟩ := (register_fraction U b x hU hdiag hx A B hmat hrhs hsol t ht z hz).bits_two_pow
  have he : q=z := by exact_mod_cast hq
  rwa [he] at hb

end
end SPLP.BackSubstitution
