/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic
import Mathlib.Data.Int.NatAbs

namespace SPLP.Encoding
noncomputable section
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
/-- Integer determinant bound from the Leibniz formula, with the exact
factorial and power used by the manuscript. -/
theorem det_natAbs_le (A : Matrix κ κ ℤ) (K : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ K) :
    A.det.natAbs ≤ (Fintype.card κ).factorial * K ^ Fintype.card κ := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm κ, (((Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i)).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm κ, K ^ Fintype.card κ := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [Int.natAbs_mul, Int.units_natAbs, one_mul]
      have hp : (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs :=
        map_prod Int.natAbsHom _ _
      rw [hp]
      calc
        _ ≤ ∏ _i : κ, K := Finset.prod_le_prod' (fun i _ => hA (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

omit [Fintype ι] in
theorem cramer_natAbs_le (A : Matrix κ κ ℤ) (b : κ → ℤ) (K : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ K) (hb : ∀ i, (b i).natAbs ≤ K) (j : κ) :
    (A.cramer b j).natAbs ≤ (Fintype.card κ).factorial * K ^ Fintype.card κ := by
  rw [Matrix.cramer_apply]
  apply det_natAbs_le
  intro i k
  by_cases hk : k = j
  · subst k
    simpa using hb i
  · simpa [Matrix.updateCol, hk] using hA i k

omit [Fintype κ] [DecidableEq κ] in
/-- Integer Gram entries and right-hand sides have height at most `m H^2`.
The same input height is allowed for the target and every column. -/
theorem normalSystem_height (A : Matrix ι κ ℤ) (b : ι → ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) :
    (∀ i j, ((A.transpose * A) i j).natAbs ≤ Fintype.card ι * H ^ 2) ∧
    (∀ j, ((A.transpose *ᵥ b) j).natAbs ≤ Fintype.card ι * H ^ 2) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ k, (A k i * A k j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _k : ι, H ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [Int.natAbs_mul, pow_two]
        exact Nat.mul_le_mul (hA k i) (hA k j)
      _ = _ := by simp
  · intro j
    change (∑ k, A k j * b k).natAbs ≤ _
    calc
      _ ≤ ∑ k, (A k j * b k).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _k : ι, H ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [Int.natAbs_mul, pow_two]
        exact Nat.mul_le_mul (hA k j) (hb k)
      _ = _ := by simp

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem minor_bound_mono {s n K : ℕ} (hs : s ≤ n) (hK : 1 ≤ K) :
    s.factorial * K ^ s ≤ n.factorial * K ^ n :=
  Nat.mul_le_mul (Nat.factorial_le hs) (pow_le_pow_right₀ hK hs)

/-- The determinant and all Cramer numerators share the printed bound. -/
theorem normalSystem_minors (A : Matrix ι κ ℤ) (b : ι → ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) :
    (A.transpose * A).det.natAbs ≤
      (Fintype.card κ).factorial * (Fintype.card ι * H ^ 2) ^ Fintype.card κ ∧
    (∀ j, ((A.transpose * A).cramer (A.transpose *ᵥ b) j).natAbs ≤
      (Fintype.card κ).factorial * (Fintype.card ι * H ^ 2) ^ Fintype.card κ) := by
  have h := normalSystem_height A b H hA hb
  exact ⟨det_natAbs_le _ _ h.1, cramer_natAbs_le _ _ _ h.1 h.2⟩

end
end SPLP.Encoding
