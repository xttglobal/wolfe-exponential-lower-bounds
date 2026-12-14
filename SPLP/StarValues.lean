/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarBase

namespace SPLP.Star
noncomputable section

/-- The edge sum is exactly the two-case formula printed for the star. -/
theorem setFunction_eq_piecewise (c : ℝ) (b : ℕ) (S : Finset (Option (Fin (b + 1)))) :
    setFunction c b S = if none ∈ S then ((b + 2 - S.card : ℕ) : ℝ)
      else ∑ j ∈ Finset.univ.filter (fun j : Fin (b + 1) => some j ∈ S), c ^ (j.val + 1) := by
  by_cases hn : none ∈ S
  · rw [if_pos hn]
    have hcard : (1 : ℝ) + (∑ j : Fin (b + 1), if some j ∈ S then 1 else 0) = S.card := by
      have h : (∑ i : Option (Fin (b + 1)), if i ∈ S then (1 : ℝ) else 0) = S.card := by simp
      simpa only [Fintype.sum_option, if_pos hn] using h
    have hsum : setFunction c b S + (∑ j : Fin (b + 1), if some j ∈ S then (1 : ℝ) else 0) = b + 1 := by
      unfold setFunction
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _j : Fin (b + 1), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : some j ∈ S <;> simp [edgeValue, hn, hj]
        _ = b + 1 := by simp
    have hle : S.card ≤ b + 2 := by
      have h := Finset.card_le_card (Finset.subset_univ S)
      simpa only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.add_assoc] using h
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_ofNat]
    linarith
  · simp [setFunction, edgeValue, hn, Finset.sum_filter]

theorem setFunction_integral (c b : ℕ) (S : Finset (Option (Fin (b + 1)))) :
    ∃ a : ℕ, setFunction (c : ℝ) b S = a := by
  refine ⟨∑ j : Fin (b + 1), if none ∈ S then (if some j ∈ S then 0 else 1)
    else if some j ∈ S then c ^ (j.val + 1) else 0, ?_⟩
  simp [setFunction, edgeValue, Nat.cast_sum, Nat.cast_ite]

theorem sum_powers_lt {c : ℝ} (hc : 2 ≤ c) (r : ℕ) :
    (∑ j : Fin r, c ^ (j.val + 1)) < 2 * c ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hp := pow_nonneg (show 0 ≤ c by linarith) r
    have hmul := mul_nonneg hp (show 0 ≤ c - 2 by linarith)
    rw [pow_succ]
    nlinarith

theorem setFunction_value_bound {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (S : Finset (Option (Fin (b + 1)))) :
    0 ≤ setFunction c b S ∧ setFunction c b S < 2 * c ^ (b + 1) := by
  refine ⟨setFunction_nonneg (by linarith) b S, ?_⟩
  apply lt_of_le_of_lt _ (sum_powers_lt (by linarith : 2 ≤ c) (b + 1))
  apply Finset.sum_le_sum
  intro j _
  have hp : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ (by linarith)
  dsimp [edgeValue]
  split_ifs <;> linarith

end
end SPLP.Star
