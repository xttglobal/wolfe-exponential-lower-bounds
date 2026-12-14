/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGraphBundleLaw

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

theorem choose_three_real {q : ℕ} (hq : 3 ≤ q) :
    (q.choose 3 : ℝ) = (q : ℝ) * (q - 1) * (q - 2) / 6 := by
  have hn := Nat.descFactorial_eq_factorial_mul_choose q 3
  norm_num [Nat.descFactorial, Nat.factorial] at hn
  have hh : ((q - 2 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) * (q : ℝ)) =
      6 * (q.choose 3 : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)] at hh
  norm_num at hh
  nlinarith only [hh]

/-- The printed edge tail, with the concrete degree premise discharged. -/
theorem bundle_edges_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {q : ℕ} (hq : 3 ≤ q) :
    FiniteCoins.expectation b (fun B : Sources q 0 → Bool =>
      FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool =>
        (FiniteCoins.selectedEdgeCount (edgeSource q 0) B C : ℝ) < b ^ 3 * (q.choose 3 : ℝ) / 4)) ≤
      Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16) := by
  have hM : 0 < ((q - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 2 by omega)
  have hp1 : b ^ 2 ≤ 1 := by nlinarith
  have hdeg (i : Sources q 0) : (sourceDegree q 0 i : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by
    have hi : sourceDegree q 0 i ≤ q - 2 := by simpa using sourceDegree_le q 0 i
    exact_mod_cast hi
  have hs : (∑ i : Sources q 0, (sourceDegree q 0 i : ℝ)) = (q.choose 3 : ℝ) := by
    rw [← Nat.cast_sum, initial_sourceDegree_total]
  have hh := FiniteCoins.twoLevel_lower_tail hb hb1 (sq_nonneg b) hp1 hM
    (edgeSource q 0) (fun i => (sourceDegree q 0 i : ℝ))
    (fun i => Nat.cast_nonneg _) hdeg (potential_degree_real q 0)
  rw [hs] at hh
  have ht : b ^ 2 * (b * (q.choose 3 : ℝ)) = b ^ 3 * (q.choose 3 : ℝ) := by ring
  have he : -(b * (q.choose 3 : ℝ)) / (8 * ((q - 2 : ℕ) : ℝ)) =
      -(b * q * (q - 1)) / 48 := by
    rw [choose_three_real hq, Nat.cast_sub (by omega : 2 ≤ q)]
    norm_num
    have hq2 : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    field_simp [hq2] <;> ring
  rwa [ht, he] at hh

/-- Include the initial insertion and all phase/source counts. -/
theorem bundle_lower_tail {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {q : ℕ} (hq : 3 ≤ q) :
    FiniteCoins.expectation b (fun B : Sources q 0 → Bool =>
      FiniteCoins.mass (b ^ 2) (fun C : Edges q 0 → Bool =>
        ((1 + bundleLength q 0 B C : ℕ) : ℝ) <
          (q + 1 : ℕ) + b ^ 3 * (q.choose 3 : ℝ) / 4)) ≤
      Real.exp (-(b * q * (q - 1)) / 48) + Real.exp (-(b ^ 3 * (q.choose 3 : ℝ)) / 16) := by
  apply le_trans _ (bundle_edges_lower_tail hb hb1 hq)
  apply FiniteCoins.expectation_mono hb hb1
  intro B
  apply FiniteCoins.mass_mono (sq_nonneg b) (by nlinarith : b ^ 2 ≤ 1)
  intro C hC
  have hh : (q : ℝ) + (FiniteCoins.selectedEdgeCount (edgeSource q 0) B C : ℝ) ≤
      (bundleLength q 0 B C : ℝ) := by exact_mod_cast bundleLength_edges_le q 0 B C
  push_cast at hC
  linarith

end
end SPLP.Window.GraphComparison
