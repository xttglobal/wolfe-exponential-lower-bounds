/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteBiasedCoins

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Independent fresh words, expressed as nested finite sums. This avoids
enumerating or elaborating a single exponentially large function space. -/
def listExpectation (b : ℝ) : ℕ → (List (ι → Bool) → ℝ) → ℝ
  | 0, f => f []
  | depth + 1, f => expectation b (fun w => listExpectation b depth (fun ws => f (w :: ws)))

theorem listExpectation_congr (b : ℝ) (depth : ℕ) (f g : List (ι → Bool) → ℝ)
    (h : ∀ ws, ws.length = depth → f ws = g ws) :
    listExpectation b depth f = listExpectation b depth g := by
  induction depth generalizing f g with
  | zero => exact h [] rfl
  | succ depth ih =>
    apply congrArg (expectation b)
    funext w
    apply ih
    intro ws hw
    exact h (w :: ws) (by simp only [List.length_cons, hw])

theorem listExpectation_const (b c : ℝ) (depth : ℕ) :
    listExpectation b depth (fun _ : List (ι → Bool) => c) = c := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp only [listExpectation, ih, expectation_const]

theorem listExpectation_eq_const (b c : ℝ) (depth : ℕ) (f : List (ι → Bool) → ℝ)
    (h : ∀ ws, ws.length = depth → f ws = c) : listExpectation b depth f = c :=
  (listExpectation_congr b depth f (fun _ => c) h).trans (listExpectation_const b c depth)

theorem listExpectation_nonneg {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (depth : ℕ) (f : List (ι → Bool) → ℝ)
    (h : ∀ ws, ws.length = depth → 0 ≤ f ws) : 0 ≤ listExpectation b depth f := by
  induction depth generalizing f with
  | zero => exact h [] rfl
  | succ depth ih =>
    apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg (weight_nonneg hb hb1 w)
    apply ih
    intro ws hw
    exact h (w :: ws) (by simp only [List.length_cons, hw])

/-- A one-word law identity transports independent lists without any
extra conditional-independence assumption. -/
theorem listExpectation_map {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : ℝ) (project : (ι → Bool) → (κ → Bool))
    (h : ∀ f : (κ → Bool) → ℝ, expectation b (fun w => f (project w)) = expectation b f)
    (depth : ℕ) (f : List (κ → Bool) → ℝ) :
    listExpectation b depth (fun ws => f (ws.map project)) = listExpectation b depth f := by
  induction depth generalizing f with
  | zero => rfl
  | succ depth ih =>
    simp only [listExpectation, List.map_cons]
    calc
      _ = expectation b (fun w => listExpectation b depth (fun ws => f (project w :: ws))) := by
        apply congrArg (expectation b)
        funext w
        exact ih (fun ws => f (project w :: ws))
      _ = _ := h (fun w : κ → Bool => listExpectation b depth (fun ws => f (w :: ws)))

end
end SPLP.FiniteCoins
