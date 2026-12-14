/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteWeightedCoinScaling

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def potentialEdgeCount (source : β → α) (B : α → Bool) : ℕ :=
  ∑ e, (B (source e)).toNat

def selectedEdgeCount (source : β → α) (B : α → Bool) (C : β → Bool) : ℕ :=
  ∑ e, (B (source e)).toNat * (C e).toNat

omit [Fintype α] [DecidableEq α] in
/-- Conditional on the source word, use zero-one weights directly.
No separate probability space or binomial-law assumption is needed. -/
theorem selectedEdgeCount_half_tail {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (source : β → α) (B : α → Bool) :
    mass p (fun C => (selectedEdgeCount source B C : ℝ) < p * (potentialEdgeCount source B : ℝ) / 2) ≤
      Real.exp (-(p * (potentialEdgeCount source B : ℝ)) / 8) := by
  let a : β → ℝ := fun e => ((B (source e)).toNat : ℝ)
  have ha (e : β) : 0 ≤ a e ∧ a e ≤ 1 := by
    cases he : B (source e) <;> simp [a, he]
  have hs : (∑ e, a e) = (potentialEdgeCount source B : ℝ) := by
    simp only [a, potentialEdgeCount, Nat.cast_sum]
  have hc (C : β → Bool) : weightedCoinSum a C = (selectedEdgeCount source B C : ℝ) := by
    simp only [weightedCoinSum, a, selectedEdgeCount, Nat.cast_sum, Nat.cast_mul]
  have hh := weightedCoinSum_lower_tail hp hp1 a (fun e => (ha e).1) (fun e => (ha e).2)
  simpa only [hs, hc] using hh

/-- Two independent coin families: source parameter b, edge parameter p.
The only combinatorial premise is the pointwise weighted-degree identity.
The concrete graph supplies this identity separately. -/
theorem twoLevel_lower_tail {b p M : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M)
    (source : β → α) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) (haM : ∀ i, a i ≤ M)
    (hdegree : ∀ B, (potentialEdgeCount source B : ℝ) = weightedCoinSum a B) :
    expectation b (fun B : α → Bool =>
      mass p (fun C : β → Bool => (selectedEdgeCount source B C : ℝ) < p * (b * ∑ i, a i) / 4)) ≤
      Real.exp (-(b * ∑ i, a i) / (8 * M)) + Real.exp (-(p * (b * ∑ i, a i)) / 16) := by
  let μ : ℝ := b * ∑ i, a i
  let ε : ℝ := Real.exp (-(p * μ) / 16)
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hs : mass b (fun B => (potentialEdgeCount source B : ℝ) < μ / 2) ≤
      Real.exp (-μ / (8 * M)) := by
    calc
      _ = mass b (fun B => weightedCoinSum a B < μ / 2) :=
        mass_congr b _ _ (fun B => by rw [hdegree B])
      _ ≤ _ := weightedCoinSum_scaled_lower_tail hb hb1 hM a ha haM
  have hc (B : α → Bool) :
      mass p (fun C : β → Bool => (selectedEdgeCount source B C : ℝ) < p * μ / 4) ≤
        (if (potentialEdgeCount source B : ℝ) < μ / 2 then 1 else 0 : ℝ) + ε := by
    by_cases hB : (potentialEdgeCount source B : ℝ) < μ / 2
    · rw [if_pos hB]
      have hm : mass p (fun C : β → Bool => (selectedEdgeCount source B C : ℝ) < p * μ / 4) ≤ 1 := by
        calc
          _ ≤ mass p (fun _ : β → Bool => True) := mass_mono hp hp1 (fun _ _ => trivial)
          _ = 1 := mass_true p
      linarith
    · rw [if_neg hB, zero_add]
      have hm := mul_le_mul_of_nonneg_left (not_lt.mp hB) hp
      have ht : p * μ / 4 ≤ p * (potentialEdgeCount source B : ℝ) / 2 := by nlinarith only [hm]
      calc
        _ ≤ mass p (fun C : β → Bool => (selectedEdgeCount source B C : ℝ) <
            p * (potentialEdgeCount source B : ℝ) / 2) :=
          mass_mono hp hp1 (fun _ h => lt_of_lt_of_le h ht)
        _ ≤ Real.exp (-(p * (potentialEdgeCount source B : ℝ)) / 8) :=
          selectedEdgeCount_half_tail hp hp1 source B
        _ ≤ ε := Real.exp_le_exp.mpr (by nlinarith only [hm])
  calc
    _ ≤ expectation b (fun B : α → Bool =>
        (if (potentialEdgeCount source B : ℝ) < μ / 2 then 1 else 0 : ℝ) + ε) :=
      expectation_mono hb hb1 _ _ hc
    _ = expectation b (fun B : α → Bool =>
        (if (potentialEdgeCount source B : ℝ) < μ / 2 then 1 else 0 : ℝ)) + ε := by
      simpa only [one_mul, expectation_const] using expectation_affine b 1 1
        (fun B : α → Bool => (if (potentialEdgeCount source B : ℝ) < μ / 2 then 1 else 0 : ℝ))
        (fun _ => ε)
    _ = mass b (fun B : α → Bool => (potentialEdgeCount source B : ℝ) < μ / 2) + ε := by
      rw [← mass_eq_expectation_indicator]
    _ ≤ _ := add_le_add hs le_rfl

end
end SPLP.FiniteCoins
