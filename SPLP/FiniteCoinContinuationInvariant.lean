/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinTapeLaw

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

variable {ι σ : Type} [Fintype ι] [DecidableEq ι]

/-- A one-call continuation equation propagates through every finite
independent call sequence. The state space need not be finite. -/
theorem listExpectation_continuation (b : ℝ) (step : σ → (ι → Bool) → σ)
    (V : σ → ℝ) (hV : ∀ s, V s = expectation b (fun w => V (step s w)))
    (depth : ℕ) (s : σ) :
    listExpectation b depth (fun ws => V (ws.foldl step s)) = V s := by
  induction depth generalizing s with
  | zero => rfl
  | succ depth ih =>
    change expectation b (fun w => listExpectation b depth
      (fun ws => V (ws.foldl step (step s w)))) = V s
    calc
      _ = expectation b (fun w => V (step s w)) := by
        apply congrArg (expectation b)
        funext w
        exact ih (step s w)
      _ = V s := (hV s).symm

/-- The same invariant for the original flat product of independent
per-call coin words, not merely a recursively defined random process. -/
theorem expectation_continuation (b : ℝ) (step : σ → (ι → Bool) → σ)
    (V : σ → ℝ) (hV : ∀ s, V s = expectation b (fun w => V (step s w)))
    (depth : ℕ) (s : σ) :
    expectation b (fun w : Fin depth × ι → Bool =>
      V ((List.ofFn (fun t i => w (t, i))).foldl step s)) = V s := by
  rw [expectation_ofFn b depth (fun ws : List (ι → Bool) => V (ws.foldl step s))]
  exact listExpectation_continuation b step V hV depth s

/-- A pointwise terminal-value identity converts the continuation
invariant into the exact output law. Uniform stopping is supplied as a
pointwise theorem; no conditional independence is assumed here. -/
theorem expectation_output_of_continuation (b : ℝ) (step : σ → (ι → Bool) → σ)
    (V : σ → ℝ) (hV : ∀ s, V s = expectation b (fun w => V (step s w)))
    (depth : ℕ) (s : σ) (output : (Fin depth × ι → Bool) → ℝ)
    (hout : ∀ w, output w = V ((List.ofFn (fun t i => w (t, i))).foldl step s)) :
    expectation b output = V s := by
  have he : output = fun w : Fin depth × ι → Bool =>
      V ((List.ofFn (fun t i => w (t, i))).foldl step s) := funext hout
  rw [he]
  exact expectation_continuation b step V hV depth s

end
end SPLP.FiniteCoins
