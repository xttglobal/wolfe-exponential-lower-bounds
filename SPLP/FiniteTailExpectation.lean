/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBiasedCoins

namespace SPLP.FiniteLaw
noncomputable section
open scoped Classical

/-- Finite layer-cake expansion, valid for an arbitrary real function. -/
theorem nat_value_expansion (f : ℕ → ℝ) (M x : ℕ) (hx : x ≤ M) :
    f x = f 0 + ∑ i ∈ Finset.range M, if i < x then f (i + 1) - f i else 0 := by
  induction M generalizing x with
  | zero =>
    have h : x = 0 := by omega
    simp [h]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : x ≤ M
    · rw [if_neg (by omega), add_zero]
      exact ih x h
    · have he : x = M + 1 := by omega
      subst x
      rw [if_pos (Nat.lt_succ_self M)]
      have hs : (∑ i ∈ Finset.range M, if i < M + 1 then f (i + 1) - f i else 0) =
          ∑ i ∈ Finset.range M, if i < M then f (i + 1) - f i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiM := Finset.mem_range.mp hi
        simp [hiM, show i < M + 1 by omega]
      rw [hs]
      linarith [ih M le_rfl]

theorem weighted_value_expansion {α : Type} [Fintype α]
    (w : α → ℝ) (X : α → ℕ) (f : ℕ → ℝ) (M : ℕ) (hX : ∀ a, X a ≤ M) :
    (∑ a, w a * f (X a)) = f 0 * (∑ a, w a) +
      ∑ i ∈ Finset.range M, (f (i + 1) - f i) * (∑ a, if i < X a then w a else 0) := by
  have hex (a : α) : w a * f (X a) = w a * f 0 +
      ∑ i ∈ Finset.range M, w a * (if i < X a then f (i + 1) - f i else 0) := by
    rw [nat_value_expansion f M (X a) (hX a), mul_add, Finset.mul_sum]
  simp_rw [hex]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · rw [← Finset.sum_mul]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : i < X a <;> simp [h, mul_comm]

theorem weighted_cut {α : Type} [Fintype α] (w : α → ℝ) (X : α → ℕ) (i : ℕ) :
    (∑ a, w a) = (∑ a, if X a < i + 1 then w a else 0) +
      ∑ a, if i < X a then w a else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i < X a
  · simp [h, show ¬X a < i + 1 by omega]
  · simp [h, show X a < i + 1 by omega]

/-- Lower-tail domination implies every increasing expectation inequality.
Weights need only equal total mass; conditioning may give mass zero.
Finite maxima supply all bounds, so callers need no horizon certificate. -/
theorem expectation_ge_of_lower_tails {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (X : α → ℕ) (Y : β → ℕ)
    (hmass : (∑ a, w a) = ∑ c, v c)
    (htail : ∀ t : ℕ, (∑ a, if X a < t then w a else 0) ≤
      ∑ c, if Y c < t then v c else 0)
    (f : ℕ → ℝ) (hf : Monotone f) :
    (∑ c, v c * f (Y c)) ≤ ∑ a, w a * f (X a) := by
  let M := max (Finset.univ.sup X) (Finset.univ.sup Y)
  have hX (a : α) : X a ≤ M :=
    (Finset.le_sup (Finset.mem_univ a)).trans (le_max_left _ _)
  have hY (c : β) : Y c ≤ M :=
    (Finset.le_sup (Finset.mem_univ c)).trans (le_max_right _ _)
  rw [weighted_value_expansion v Y f M hY, weighted_value_expansion w X f M hX, hmass]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hf (Nat.le_succ i)))
  have hx := weighted_cut w X i
  have hy := weighted_cut v Y i
  have ht := htail (i + 1)
  linarith

end
end SPLP.FiniteLaw
