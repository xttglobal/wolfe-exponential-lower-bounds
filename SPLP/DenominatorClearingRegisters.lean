/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteDenominatorClearing

namespace SPLP.Encoding
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def clearingDenominator (d : κ → ℕ) : ℕ := ∏ i, d i

def clearedNumerator (a : κ → ℤ) (d : κ → ℕ) (i : κ) : ℤ :=
  a i*(∏ j ∈ Finset.univ.erase i, d j : ℕ)

/-- Multiplying denominators and the numerator by all other denominators.
Every partial product is included, independently of multiplication order. -/
inductive ClearingRegister (a : κ → ℤ) (d : κ → ℕ) : ℤ → Prop
  | numerator (i : κ) : ClearingRegister a d (a i)
  | denominator (i : κ) : ClearingRegister a d (d i)
  | product (S : Finset κ) : ClearingRegister a d (∏ i ∈ S, d i : ℕ)
  | scaled (i : κ) (S : Finset κ) : ClearingRegister a d (a i*(∏ j ∈ S, d j : ℕ))

omit [DecidableEq κ] in
theorem clearing_register_bound (a : κ → ℤ) (d : κ → ℕ) {H : ℕ} (hH : 1 ≤ H)
    (ha : ∀ i, (a i).natAbs ≤ H) (hd : ∀ i, d i ≤ H)
    {z : ℤ} (hz : ClearingRegister a d z) : z.natAbs ≤ H^(Fintype.card κ+1) := by
  have hprod (S : Finset κ) : (∏ i ∈ S, d i) ≤ H^Fintype.card κ := by
    calc
      _ ≤ ∏ _i ∈ S, H := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hd i)
      _ = H^S.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right hH S.card_le_univ
  have hinput : H ≤ H^(Fintype.card κ+1) := by
    calc
      H = H^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right hH (by omega)
  cases hz with
  | numerator i => exact (ha i).trans hinput
  | denominator i => simpa only [Int.natAbs_natCast] using (hd i).trans hinput
  | product S =>
    simpa only [Int.natAbs_natCast] using (hprod S).trans
      (Nat.pow_le_pow_right hH (Nat.le_succ _))
  | scaled i S =>
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul (ha i) (hprod S)).trans_eq (by rw [pow_succ];ring)

omit [DecidableEq κ] in
theorem clearing_register_bits (a : κ → ℤ) (d : κ → ℕ) (L : ℕ)
    (ha : ∀ i, (a i).natAbs ≤ 2^L) (hd : ∀ i, d i ≤ 2^L)
    {z : ℤ} (hz : ClearingRegister a d z) : rationalBits (z : ℚ) ≤ L*(Fintype.card κ+1)+3 := by
  have hb := clearing_register_bound a d (Nat.one_le_two_pow) ha hd hz
  rw [← pow_mul] at hb
  have hh := log2_le_of_le_two_pow hb
  simpa only [rationalBits,Rat.num_intCast,Rat.den_intCast,
    show Nat.log2 1=0 from rfl,Nat.add_zero] using Nat.add_le_add_right hh 3

omit [DecidableEq κ] in
theorem clearing_denominator_pos (d : κ → ℕ) (hd : ∀ i, 0 < d i) :
    0 < clearingDenominator d := Finset.prod_pos (fun i _ => hd i)

theorem cleared_numerator_eq (a : κ → ℤ) (d : κ → ℕ) (hd : ∀ i, 0 < d i)
    (x : κ → ℝ) (hx : ∀ i, x i=(a i : ℝ)/d i) (i : κ) :
    (clearedNumerator a d i : ℝ)=(clearingDenominator d : ℝ)*x i := by
  have he : (∏ j ∈ Finset.univ.erase i, d j)*d i=clearingDenominator d :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [hx i,← he]
  simp only [clearedNumerator,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
  field_simp

/-- One product for the common denominator and at most M+1 products for
each of M cleared coordinates. Input rational representations are supplied. -/
def clearingOperations (M : ℕ) : ℕ := M*(M+2)

end
end SPLP.Encoding
