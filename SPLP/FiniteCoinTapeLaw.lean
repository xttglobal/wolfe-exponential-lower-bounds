/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinWordPairs

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

def headTailWord {ι : Type} {depth : ℕ} (u : ι → Bool) (v : Fin depth × ι → Bool) :
    Fin (depth + 1) × ι → Bool :=
  fun p => Fin.cases (u p.2) (fun j => v (j, p.2)) p.1

@[simp] theorem headTailWord_zero {ι : Type} {depth : ℕ}
    (u : ι → Bool) (v : Fin depth × ι → Bool) (i : ι) : headTailWord u v (0, i) = u i := rfl

@[simp] theorem headTailWord_succ {ι : Type} {depth : ℕ}
    (u : ι → Bool) (v : Fin depth × ι → Bool) (j : Fin depth) (i : ι) :
    headTailWord u v (j.succ, i) = v (j, i) := rfl

def headTailEquiv (ι : Type) (depth : ℕ) :
    (Fin (depth + 1) × ι → Bool) ≃ ((ι → Bool) × (Fin depth × ι → Bool)) where
  toFun w := (fun i => w (0, i), fun p => w (p.1.succ, p.2))
  invFun p := headTailWord p.1 p.2
  left_inv w := by
    funext p
    rcases p with ⟨j, i⟩
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  right_inv p := by cases p; rfl

theorem headTailWord_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℝ) {depth : ℕ} (u : ι → Bool) (v : Fin depth × ι → Bool) :
    weight b (headTailWord u v) = weight b u * weight b v := by
  simp [weight, Fintype.prod_prod_type, Fin.prod_univ_succ, headTailWord]

theorem expectation_headTail {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (depth : ℕ) (f : (Fin (depth + 1) × ι → Bool) → ℝ) :
    expectation b f = expectation b (fun u => expectation b (fun v => f (headTailWord u v))) :=
  expectation_split b (headTailEquiv ι depth) (headTailWord_weight b) f

/-- The flat call-coordinate product law is exactly independent
sequential sampling. This identifies the original finite sample space. -/
theorem expectation_ofFn {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (depth : ℕ) (f : List (ι → Bool) → ℝ) :
    expectation b (fun w : Fin depth × ι → Bool => f (List.ofFn (fun t i => w (t, i)))) =
      listExpectation b depth f := by
  induction depth generalizing f with
  | zero => simp [List.ofFn_zero, listExpectation, expectation_const]
  | succ depth ih =>
    rw [expectation_headTail]
    simp only [List.ofFn_succ, headTailWord_zero, headTailWord_succ, listExpectation]
    apply congrArg (expectation b)
    funext u
    exact ih (fun ws => f (u :: ws))

end
end SPLP.FiniteCoins
