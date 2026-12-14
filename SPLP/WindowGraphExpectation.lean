/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBinomialExpectation

namespace SPLP.Window.GraphComparison
noncomputable section
open scoped Classical

/-- One new coordinate: B is Bernoulli(b), and each of the j previously
selected sources contributes an independent Bernoulli(b^2) edge.
The state records (phase length, selected-source count). -/
def layerExpectation (b : ℝ) (f : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : ℝ :=
  (1 - b) * FiniteCoins.binomialExpectation (b ^ 2) s.2 (fun c => f (s.1 + c, s.2)) +
    b * FiniteCoins.binomialExpectation (b ^ 2) s.2 (fun c => f (s.1 + 1 + c, s.2 + 1))

theorem layerExpectation_const (b c : ℝ) :
    layerExpectation b (fun _ => c) = fun _ => c := by
  funext s
  simp only [layerExpectation, FiniteCoins.binomialExpectation_const]
  ring

theorem layerExpectation_payoff_mono {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (f g : ℕ × ℕ → ℝ) (h : ∀ s, f s ≤ g s) (s : ℕ × ℕ) :
    layerExpectation b f s ≤ layerExpectation b g s := by
  have hp : 0 ≤ b ^ 2 := sq_nonneg b
  have hp1 : b ^ 2 ≤ 1 := by nlinarith
  unfold layerExpectation
  exact add_le_add
    (mul_le_mul_of_nonneg_left (FiniteCoins.binomialExpectation_mono hp hp1 _ _ _ (fun c => h _)) (by linarith))
    (mul_le_mul_of_nonneg_left (FiniteCoins.binomialExpectation_mono hp hp1 _ _ _ (fun c => h _)) hb)

/-- The two-statistic transition preserves coordinatewise increasing
payoffs. This is the invariant needed to compose all coordinate layers. -/
theorem layerExpectation_monotone {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (f : ℕ × ℕ → ℝ) (hf : Monotone f) : Monotone (layerExpectation b f) := by
  intro s t hst
  have hp : 0 ≤ b ^ 2 := sq_nonneg b
  have hp1 : b ^ 2 ≤ 1 := by nlinarith
  have hL : s.1 ≤ t.1 := hst.1
  have hJ : s.2 ≤ t.2 := hst.2
  have hc (B : ℕ) :
      FiniteCoins.binomialExpectation (b ^ 2) s.2 (fun c => f (s.1 + B + c, s.2 + B)) ≤
        FiniteCoins.binomialExpectation (b ^ 2) t.2 (fun c => f (t.1 + B + c, t.2 + B)) := by
    apply (FiniteCoins.binomialExpectation_mono hp hp1 s.2 _ _ (fun c =>
      hf (show (s.1 + B + c, s.2 + B) ≤ (t.1 + B + c, t.2 + B) from ⟨by omega, by omega⟩))).trans
    apply FiniteCoins.binomialExpectation_mono_trials hp hp1 _ _ hJ
    intro a c hac
    exact hf ⟨by omega, le_rfl⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only [Nat.add_zero] at h0
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
    (mul_le_mul_of_nonneg_left h1 hb)

/-- n successive added coordinates above the one-call bottom phase. -/
def graphExpectation (b : ℝ) : ℕ → (ℕ × ℕ → ℝ) → ℝ
  | 0, f => f (1, 0)
  | n + 1, f => graphExpectation b n (layerExpectation b f)

theorem graphExpectation_const (b c : ℝ) (n : ℕ) :
    graphExpectation b n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [graphExpectation, layerExpectation_const, ih]

theorem graphExpectation_mono {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ)
    (f g : ℕ × ℕ → ℝ) (h : ∀ s, f s ≤ g s) :
    graphExpectation b n f ≤ graphExpectation b n g := by
  induction n generalizing f g with
  | zero => exact h (1, 0)
  | succ n ih => exact ih _ _ (layerExpectation_payoff_mono hb hb1 f g h)

end
end SPLP.Window.GraphComparison
