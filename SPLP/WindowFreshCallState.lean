/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshPhaseCall
import SPLP.FiniteCoinWindowRestriction
import SPLP.FiniteCoinContinuationInvariant

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Literal call state after the initial insertion. The counter records
completed major cycles; zero prefix length is absorbing. -/
structure CallState (k : ℕ) where
  q : ℕ
  n : ℕ
  rows : Rows (Fin (n + 1))
  shape : q + (n + 1) = k
  cost : ℕ

namespace CallState

def initial (k : ℕ) : CallState (k + 1) := ⟨k, 0, Rows.empty.grow, rfl, 1⟩

def step {k : ℕ} : CallState k → (Fin k → Bool) → CallState k
  | ⟨0, n, F, hk, a⟩, _ => ⟨0, n, F, hk, a⟩
  | ⟨q + 1, n, F, hk, a⟩, w =>
      let word := FiniteCoins.restrictWindowWord (q + 1) (n + 1) k hk w
      if he : fixedSupport F word = ∅ then
        ⟨q, n + 1, F.grow, by omega, a + 1⟩
      else
        ⟨q + 1, n, advance F word he, hk, a + 1⟩

def value {k : ℕ} (b : ℝ) (f : ℕ → ℝ) (s : CallState k) : ℝ :=
  freshPhasesExpectation b s.q s.n s.rows (fun rest => f (s.cost + rest))

theorem step_absorbing {k : ℕ} (s : CallState k) (h : s.q = 0) (w : Fin k → Bool) :
    step s w = s := by
  rcases s with ⟨q, n, F, hk, a⟩
  dsimp only at h
  subst q
  rfl

theorem step_cost {k : ℕ} (s : CallState k) (h : 0 < s.q) (w : Fin k → Bool) :
    (step s w).cost = s.cost + 1 := by
  rcases s with ⟨q, n, F, hk, a⟩
  cases q with
  | zero => simp at h
  | succ q => simp only [step]; split_ifs <;> rfl

theorem value_terminal {k : ℕ} (b : ℝ) (f : ℕ → ℝ) (s : CallState k) (h : s.q = 0) :
    value b f s = f s.cost := by
  simp only [value, h, freshPhasesExpectation, Nat.add_zero]

/-- The phase continuation is harmonic for one actual global coin word. -/
theorem value_call {k : ℕ} (b : ℝ) (f : ℕ → ℝ) (s : CallState k) :
    value b f s = FiniteCoins.expectation b (fun w => value b f (step s w)) := by
  rcases s with ⟨q, n, F, hk, a⟩
  cases q with
  | zero => simp [value, step, freshPhasesExpectation, FiniteCoins.expectation_const]
  | succ q =>
    have h := freshPhasesExpectation_call b q n F (fun rest => f (a + rest))
    rw [← FiniteCoins.expectation_restrictWindowWord b (q + 1) (n + 1) k hk] at h
    refine h.trans ?_
    apply congrArg (FiniteCoins.expectation b)
    funext w
    by_cases he : fixedSupport F (FiniteCoins.restrictWindowWord (q + 1) (n + 1) k hk w) = ∅
    · simp only [step, dif_pos he]
      simp only [value, Nat.add_assoc]
    · simp only [step, dif_neg he]
      simp only [value, Nat.add_assoc]

def follow {k : ℕ} (s : CallState k) (words : ℕ → Fin k → Bool) (t : ℕ) : CallState k :=
  (List.ofFn (fun i : Fin t => words i.val)).foldl step s

theorem follow_zero {k : ℕ} (s : CallState k) (words : ℕ → Fin k → Bool) :
    follow s words 0 = s := rfl

theorem follow_succ {k : ℕ} (s : CallState k) (words : ℕ → Fin k → Bool) (t : ℕ) :
    follow s words (t + 1) = step (follow s words t) (words t) := by
  simp only [follow, List.ofFn_succ', List.concat_eq_append, List.foldl_concat, Fin.val_castSucc, Fin.val_last]

theorem follow_absorbing_after {k : ℕ} (s : CallState k) (words : ℕ → Fin k → Bool)
    (t u : ℕ) (h : (follow s words t).q = 0) :
    follow s words (t + u) = follow s words t := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.add_succ, follow_succ, ih]
    exact step_absorbing _ h _

end CallState
end
end SPLP.Window.Fresh
