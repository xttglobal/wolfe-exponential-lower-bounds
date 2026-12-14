/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingWindowGeometry

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- The two absolute marginals entering the CJK parameter, with their maximum. -/
def marginalSize {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (i : α) : ℝ :=
  max |f {i}| |f Finset.univ - f (Finset.univ.erase i)|

theorem erase_inl (c : ℝ) (k : ℕ) (j : Fin k) :
    setFunction c k (Finset.univ.erase (Sum.inl j)) = c ^ (j.val + 1) := by
  simp [setFunction, Block.setFunction, Block.value]

theorem erase_inr (c : ℝ) (k : ℕ) (j : Fin k) :
    setFunction c k (Finset.univ.erase (Sum.inr j)) = 1 := by
  simp [setFunction, Block.setFunction, Block.value]

theorem marginalSize_inl {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (j : Fin k) :
    marginalSize (setFunction c k) (Sum.inl j) = c ^ (j.val + 1) := by
  have hp : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ hc
  rw [marginalSize, erase_inl]
  simp [setFunction, abs_of_nonneg (le_trans zero_le_one hp), max_eq_right hp]

theorem marginalSize_inr {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (j : Fin k) :
    marginalSize (setFunction c k) (Sum.inr j) = c ^ (j.val + 1) := by
  have hp : 1 ≤ c ^ (j.val + 1) := one_le_pow₀ hc
  rw [marginalSize, erase_inr]
  simp [setFunction, abs_of_nonneg (le_trans zero_le_one hp), max_eq_left hp]

/-- The maximum is literally c^k, not just an exponential upper bound. -/
theorem marginal_bound_exact {c : ℝ} (hc : 1 ≤ c) {k : ℕ} (hk : 0 < k) :
    IsGreatest (Set.range (marginalSize (setFunction c k))) (c ^ k) := by
  constructor
  · refine ⟨Sum.inl ⟨k - 1, by omega⟩, ?_⟩
    rw [marginalSize_inl hc]
    congr 1
    simp only [Fin.val_mk]
    omega
  · rintro z ⟨i, rfl⟩
    cases i with
    | inl j =>
      rw [marginalSize_inl hc]
      exact pow_le_pow_right₀ hc (by omega)
    | inr j =>
      rw [marginalSize_inr hc]
      exact pow_le_pow_right₀ hc (by omega)

end
end SPLP.MatchingWindow
