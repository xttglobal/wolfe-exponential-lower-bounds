/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseAdvance

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Recursive remaining duration: complete the current phase, grow its
terminal rows, and continue at the next window. No execution count is
supplied as a certificate. -/
def remainingCalls (τ : ℕ → Bool) : (q n : ℕ) → Rows (Fin n) → ℕ
  | 0, _, _ => 0
  | r + 1, n, F =>
      phaseLength (fun i => τ (r + 1 + i.val)) F +
        remainingCalls τ r (n + 1) (phaseEnd (fun i => τ (r + 1 + i.val)) F).grow

/-- The actual duration remaining at any represented state equals the
canonical phase recursion. Internal labels and zero-deletion choices may
be arbitrary; no canonical window representation is required. -/
theorem actual_remaining_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) (hw : RespectsWord c k τ o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N)
    (q n : ℕ) (hk : q + n = k) (F : Rows (Fin n)) (a : ℕ) (ha : a ≤ N)
    (hs : Represents c q n k hk F (run.corral a) (run.point a)) :
    N = a + remainingCalls τ q n F := by
  induction q generalizing n a with
  | zero =>
    have he : a = N := by
      by_contra hn
      have hlt : a < N := lt_of_le_of_ne ha hn
      have ht := (fixed_window_stopping_iff hc 0 n k hk F ho).mpr rfl
      rw [← hs.2] at ht
      exact (not_le_of_gt (run.step a hlt).1) ht
    simp [remainingCalls, he]
  | succ r ih =>
    have hk' : r + (n + 1) = k := by omega
    have hp := canonical_fixed_phase (fun i : Fin n => τ (r + 1 + i.val)) F
    have hnext := hp.advance hc r n k hk hk' τ ho hw run a ha hs
    have hi := ih (n := n + 1) (hk := hk')
      (F := (phaseEnd (fun i => τ (r + 1 + i.val)) F).grow)
      (a := a + phaseLength (fun i => τ (r + 1 + i.val)) F) hnext.1 hnext.2
    simpa only [remainingCalls, Nat.add_assoc] using hi

theorem word_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) (hw : RespectsWord c k τ o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N) :
    N = remainingCalls τ k 0 Rows.empty := by
  have hs : Represents c k 0 k (Nat.add_zero k) Rows.empty (run.corral 0) (run.point 0) := by
    constructor
    · rw [run.initial_corral, initial_vertices, Set.image_singleton, fixed_anchor_vertex]
    · exact run.initial.trans (initial_fixed_point c k).symm
  simpa using actual_remaining_duration hc k τ ho hw run k 0 (Nat.add_zero k) Rows.empty 0 (by omega) hs

theorem fixedTieOracle_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool)
    {N : ℕ} (run : WolfeRun (fixedTieOracle c k τ) (boxVertices c k ∅) N) :
    N = remainingCalls τ k 0 Rows.empty :=
  word_run_duration hc k τ (fixedTieOracle_linopt hc k τ) (fixedTieOracle_respects hc k τ) run

/-- Existence at the exact recursive duration, plus the same duration for
every actual completed run of the literal fixed-word box linopt. -/
theorem fixed_word_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (τ : ℕ → Bool) :
    Nonempty (WolfeRun (fixedTieOracle c k τ) (boxVertices c k ∅) (remainingCalls τ k 0 Rows.empty)) ∧
    (∀ N (run : WolfeRun (fixedTieOracle c k τ) (boxVertices c k ∅) N),
      N = remainingCalls τ k 0 Rows.empty) := by
  obtain ⟨N, _, ⟨run⟩⟩ := termination hc k (fixedTieOracle_linopt hc k τ)
  have he := fixedTieOracle_run_duration hc k τ run
  constructor
  · rw [← he]
    exact ⟨run⟩
  · exact fun _ run => fixedTieOracle_run_duration hc k τ run

end
end SPLP.Window
