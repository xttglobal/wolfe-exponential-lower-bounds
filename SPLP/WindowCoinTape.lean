/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCoinExecution

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

structure Result (n : ℕ) where
  terminal : Rows (Fin n)
  pivots : List (Fin n)
  finished : Bool

/-- Structural recursion on the finite tape, recording every replacement
pivot. A false finish flag means precisely that the tape was exhausted. -/
def runTape {n : ℕ} (F : Rows (Fin n)) : List (Fin n → Bool) → Result n
  | [] => ⟨F, [], false⟩
  | τ :: rest =>
      if h : fixedSupport F τ = ∅ then ⟨F, [], true⟩
      else
        let out := runTape (advance F τ h) rest
        ⟨out.terminal, pivot F τ h :: out.pivots, out.finished⟩

theorem Execution.result {n : ℕ} {F D : Rows (Fin n)} {tape : List (Fin n → Bool)}
    {ps : List (Fin n)} (h : Execution F tape D ps) : runTape F tape = ⟨D, ps, true⟩ := by
  induction h with
  | stop F τ rest he => simp only [runTape, dif_pos he]
  | step F τ rest he tail ih => simp only [runTape, dif_neg he, ih]

/-- A completed result is an exact execution; an exhausted result is a
literal replacement prefix with one pivot per tape word. -/
theorem runTape_spec {n : ℕ} (F : Rows (Fin n)) (tape : List (Fin n → Bool)) :
    ((runTape F tape).finished = true → Execution F tape (runTape F tape).terminal (runTape F tape).pivots) ∧
    ((runTape F tape).finished = false →
      PhasePrefix F (runTape F tape).terminal tape.length ∧ (runTape F tape).pivots.length = tape.length) := by
  induction tape generalizing F with
  | nil =>
    constructor
    · intro hh
      simp only [runTape, Bool.false_eq_true] at hh
    · intro _
      exact ⟨PhasePrefix.nil F, rfl⟩
  | cons τ rest ih =>
    by_cases he : fixedSupport F τ = ∅
    · constructor
      · intro _
        simp only [runTape, dif_pos he]
        exact Execution.stop F τ rest he
      · intro hh
        simp only [runTape, dif_pos he, Bool.true_eq_false] at hh
    · have ht := ih (advance F τ he)
      constructor
      · intro hh
        simp only [runTape, dif_neg he] at hh ⊢
        exact Execution.step F τ rest he (ht.1 hh)
      · intro hh
        simp only [runTape, dif_neg he] at hh ⊢
        obtain ⟨hp, hlen⟩ := ht.2 hh
        refine ⟨?_, by simpa only [List.length_cons] using congrArg (fun x : ℕ => x + 1) hlen⟩
        exact PhasePrefix.step F _ _ (pivot_mem F τ he) (pivot_max F τ he) (fixedSupport_admissible F τ) hp

/-- The proved strict prefix cap rules out exhaustion, uniformly over
all coin tapes and every triangular entry. -/
theorem runTape_finishes {n : ℕ} (F : Rows (Fin (n + 1))) (tape : List (Fin (n + 1) → Bool))
    (hcap : 2 ^ n ≤ tape.length) : (runTape F tape).finished = true := by
  cases hh : (runTape F tape).finished with
  | false =>
    have hp := ((runTape_spec F tape).2 hh).1
    have ht := hp.length_lt
    omega
  | true => rfl

theorem runTape_execution {n : ℕ} (F : Rows (Fin (n + 1))) (tape : List (Fin (n + 1) → Bool))
    (hcap : 2 ^ n ≤ tape.length) :
    Execution F tape (runTape F tape).terminal (runTape F tape).pivots :=
  (runTape_spec F tape).1 (runTape_finishes F tape hcap)

theorem runTape_calls_bound {n : ℕ} (F : Rows (Fin (n + 1))) (tape : List (Fin (n + 1) → Bool))
    (hcap : 2 ^ n ≤ tape.length) :
    1 ≤ (runTape F tape).pivots.length + 1 ∧ (runTape F tape).pivots.length + 1 ≤ 2 ^ n :=
  ⟨by omega, (runTape_execution F tape hcap).toPhase.length_le⟩

theorem runTape_append_of_finished {n : ℕ} (F : Rows (Fin n)) (tape extra : List (Fin n → Bool))
    (h : (runTape F tape).finished = true) : runTape F (tape ++ extra) = runTape F tape := by
  have he := (runTape_spec F tape).1 h
  rw [(he.append extra).result, he.result]

end
end SPLP.Window.Fresh
