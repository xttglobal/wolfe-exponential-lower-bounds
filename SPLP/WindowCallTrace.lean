/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowBlockCallLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The entering rows and actual entering support at a literal oracle call. -/
abbrev CallSnapshot (n : ℕ) := Rows (Fin n) × Finset (Fin n)

@[ext] structure TracedResult (n : ℕ) where
  result : Result n
  history : List (CallSnapshot n)

def TracedResult.join {n : ℕ} (a c : TracedResult n) : TracedResult n :=
  if a.result.finished then a else ⟨a.result.join c.result, a.history ++ c.history⟩

theorem TracedResult.join_result {n : ℕ} (a c : TracedResult n) :
    (a.join c).result = a.result.join c.result := by
  cases ha : a.result.finished <;> simp [TracedResult.join, Result.join, ha]

theorem TracedResult.join_assoc {n : ℕ} (a b c : TracedResult n) :
    (a.join b).join c = a.join (b.join c) := by
  cases ha : a.result.finished <;> cases hb : b.result.finished <;>
    simp [TracedResult.join, Result.join, ha, hb, List.append_assoc]

theorem TracedResult.join_empty {n : ℕ} (a : TracedResult n) :
    a.join ⟨⟨a.result.terminal, [], false⟩, []⟩ = a := by
  rcases a with ⟨⟨F, ps, finish⟩, history⟩
  cases finish <;> simp [TracedResult.join, Result.join]

theorem TracedResult.join_of_finished {n : ℕ} (a c : TracedResult n)
    (ha : a.result.finished = true) : a.join c = a := by
  simp [TracedResult.join, ha]

theorem TracedResult.join_terminal_of_unfinished {n : ℕ} (a c : TracedResult n)
    (ha : a.result.finished = false) : (a.join c).result.terminal = c.result.terminal := by
  simp [TracedResult.join, Result.join, ha]

def traceCall {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) : TracedResult n :=
  ⟨runTape F [τ], [(F, fixedSupport F τ)]⟩

/-- The same literal interpreter, additionally retaining every call's
rows and support, including the final growth call and excluding padding. -/
def runCallTrace {n : ℕ} : Rows (Fin n) → List (Fin n → Bool) → TracedResult n
  | F, [] => ⟨⟨F, [], false⟩, []⟩
  | F, τ :: tape => (traceCall F τ).join (runCallTrace (traceCall F τ).result.terminal tape)

theorem runCallTrace_singleton {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) :
    runCallTrace F [τ] = traceCall F τ := TracedResult.join_empty _

/-- Tracing preserves the existing result exactly, including all pivots
and the flag distinguishing completion from exhaustion. -/
theorem runCallTrace_result {n : ℕ} (F : Rows (Fin n)) (tape : List (Fin n → Bool)) :
    (runCallTrace F tape).result = runTape F tape := by
  induction tape generalizing F with
  | nil => rfl
  | cons τ tape ih =>
    simp only [runCallTrace, TracedResult.join_result, traceCall, ih]
    exact (runTape_append F [τ] tape).symm

theorem runCallTrace_append {n : ℕ} (F : Rows (Fin n)) (xs ys : List (Fin n → Bool)) :
    runCallTrace F (xs ++ ys) =
      (runCallTrace F xs).join (runCallTrace (runCallTrace F xs).result.terminal ys) := by
  induction xs generalizing F with
  | nil => simp [runCallTrace, TracedResult.join, Result.join]
  | cons τ xs ih =>
    simp only [List.cons_append, runCallTrace, ih]
    rw [← TracedResult.join_assoc]
    cases ha : (traceCall F τ).result.finished <;>
      simp [TracedResult.join, Result.join, ha]

theorem runCallTrace_append_of_finished {n : ℕ} (F : Rows (Fin n))
    (xs ys : List (Fin n → Bool)) (hf : (runTape F xs).finished = true) :
    runCallTrace F (xs ++ ys) = runCallTrace F xs := by
  rw [runCallTrace_append]
  exact TracedResult.join_of_finished _ _ (by rwa [runCallTrace_result])

end
end SPLP.Window.Fresh
