/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BinaryFractionBounds
import SPLP.GraphVertexEncoding

namespace SPLP.Encoding
noncomputable section

/-- Clear all denominators of a finite rational family simultaneously.
The bound counts every supplied coordinate, without a common-denominator
hypothesis or an assumption about how the fractions were obtained. -/
theorem finite_denominator_clearing {κ : Type} [Fintype κ] {x : κ → ℝ} {H : ℕ}
    (hx : ∀ i, FractionBound (x i) H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ H^Fintype.card κ ∧
      ∃ a : κ → ℤ, ∀ i, (a i).natAbs ≤ H^(Fintype.card κ+1) ∧ (a i : ℝ) = D*x i := by
  classical
  choose a d hd ha hdH he using hx
  let D := ∏ i, d i
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => hd i)
  have hDb : D ≤ H^Fintype.card κ := by
    calc
      _ ≤ ∏ _i : κ, H := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hdH i)
      _ = _ := by simp
  let P (i : κ) := ∏ j ∈ Finset.univ.erase i, d j
  have hPD (i : κ) : P i*d i=D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hPb (i : κ) : P i ≤ H^Fintype.card κ := by
    apply le_trans _ hDb
    rw [← hPD i]
    exact Nat.le_mul_of_pos_right _ (hd i)
  refine ⟨D,hDpos,hDb,fun i => a i*P i,?_⟩
  intro i
  constructor
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ H*H^Fintype.card κ := Nat.mul_le_mul (ha i) (hPb i)
      _ = _ := by rw [pow_succ]; ring
  · rw [he i,← hPD i]
    push_cast
    have hdR : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
    field_simp

end
end SPLP.Encoding
