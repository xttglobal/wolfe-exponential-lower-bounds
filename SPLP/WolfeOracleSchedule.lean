/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeFixedLabels

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual execution with a separately chosen oracle at each call. A
history-dependent tie policy induces such a sequence along its execution. -/
structure WolfeScheduledPrefix (oracle : ℕ → E → E) (start : E) (N : ℕ) where
  point : ℕ → E
  corral : ℕ → Set E
  minorCount : ℕ → ℕ
  initial : point 0 = start
  initial_corral : corral 0 = {start}
  step : ∀ t < N, WolfeMajorCycle (oracle t) (corral t) (point t)
    (corral (t + 1)) (point (t + 1)) (minorCount t)

structure WolfeScheduledRun (oracle : ℕ → E → E) (start : E) (N : ℕ)
    extends WolfeScheduledPrefix oracle start N where
  terminal : ‖point N‖ ^ 2 ≤ inner ℝ (oracle N (point N)) (point N)

def WolfeScheduledPrefix.append {o : ℕ → E → E} {x : E} {N : ℕ}
    (run : WolfeScheduledPrefix o x N) {C : Set E} {y : E} {m : ℕ}
    (h : WolfeMajorCycle (o N) (run.corral N) (run.point N) C y m) :
    WolfeScheduledPrefix o x (N + 1) where
  point t := if t ≤ N then run.point t else y
  corral t := if t ≤ N then run.corral t else C
  minorCount t := if t < N then run.minorCount t else m
  initial := by simp [run.initial]
  initial_corral := by simp [run.initial_corral]
  step t ht := by
    by_cases hlt : t < N
    · simpa only [if_pos hlt, if_pos hlt.le, if_pos (show t + 1 ≤ N by omega)] using run.step t hlt
    · have he : t = N := by omega
      subst t
      simpa using h

def WolfePrefix.toScheduled {o : E → E} {x : E} {N : ℕ} (run : WolfePrefix o x N) :
    WolfeScheduledPrefix (fun _ => o) x N :=
  ⟨run.point, run.corral, run.minorCount, run.initial, run.initial_corral, run.step⟩

def WolfeRun.toScheduled {o : E → E} {x : E} {N : ℕ} (run : WolfeRun o x N) :
    WolfeScheduledRun (fun _ => o) x N := ⟨run.toPrefix.toScheduled, run.terminal⟩

end
end SPLP
