/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSTrace

namespace SPLP
noncomputable section

/-- The recorded values at consecutive integer times, with no assumed
description of their contents. -/
def nnlsSlice {α : Type} (f : ℕ → α) : ℕ → ℕ → List α
  | _,0 => []
  | s,n+1 => f s::nnlsSlice f (s+1) n

theorem nnlsSlice_length {α : Type} (f : ℕ → α) (s n : ℕ) :
    (nnlsSlice f s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [nnlsSlice,List.length_cons,ih]

theorem nnlsSlice_cons {α : Type} (f : ℕ → α) (s n : ℕ) (hn : 0<n) :
    nnlsSlice f s n=f s::nnlsSlice f (s+1) (n-1) := by
  cases n with
  | zero => omega
  | succ n => rfl

variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- Every interval of an actual complete run is a trace of precisely its
recorded major updates and minor paths. -/
theorem NNLSRun.trace_between {p : κ → E} {b : E} {N : ℕ}
    (run : NNLSRun p b N) (s n : ℕ) (h : s+n≤N) :
    NNLSTrace p b (run.support s) (run.weights s) (run.support (s+n)) (run.weights (s+n))
      (nnlsSlice run.support (s+1) n) (nnlsSlice run.minorPath s n) := by
  induction n generalizing s with
  | zero => simpa only [Nat.add_zero,nnlsSlice] using
      (NNLSTrace.nil : NNLSTrace p b (run.support s) (run.weights s)
        (run.support s) (run.weights s) [] [])
  | succ n ih =>
    have ht := ih (s+1) (by omega)
    have hh := NNLSTrace.step (run.step s (by omega)) ht
    convert hh using 1 <;> simp only [nnlsSlice,Nat.add_comm,Nat.add_left_comm]

theorem NNLSRun.full_trace {p : κ → E} {b : E} {N : ℕ}
    (run : NNLSRun p b N) :
    NNLSTrace p b ∅ 0 (run.support N) (run.weights N)
      (nnlsSlice run.support 1 N) (nnlsSlice run.minorPath 0 N) := by
  simpa only [Nat.zero_add,run.initial_support,run.initial_weights] using run.trace_between 0 N (by omega)

end
end SPLP
