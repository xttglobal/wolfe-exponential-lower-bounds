/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowScheduled

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- The printed window-chain conclusion: empty initial window, literal
original-coordinate corrals, exact terminal window and both transition
branches, including the forced unique ratio deletion. -/
def IsWindowChain (c : ℝ) (k : ℕ)
    (o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (N : ℕ)
    (run : WolfeScheduledRun o (boxVertices c k ∅) N) : Prop :=
  run.corral 0 = fixedCoordinates k 0 k (Nat.add_zero k) ''
    Set.range (vertices (prefixWidths c k) (windowWidths c k 0) Rows.empty) ∧
  run.point 0 = fixedCoordinates k 0 k (Nat.add_zero k)
    (point (prefixWidths c k) (windowWidths c k 0) Rows.empty) ∧
  (∀ t ≤ N, ∃ (q n : ℕ) (hk : q + n = k) (F : Rows (Fin n)),
    run.corral t = {boxVertices c k ∅} ∪
      Set.range (fun j => boxVertices c k (fullSupport q n k hk (F.row j))) ∧
    run.point t = fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F) ∧
    ((‖run.point t‖ ^ 2 ≤ inner ℝ (o t (run.point t)) (run.point t)) ↔ q = 0) ∧
    (q = 0 ↔ t = N)) ∧
  (∀ t < N, IsWindowTransition c k (o t) (run.corral t) (run.point t)
    (run.corral (t + 1)) (run.point (t + 1)) (run.minorCount t)) ∧
  run.point N = 0

theorem scheduled_run_chain {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c k ∅) N) : IsWindowChain c k o N run := by
  have h := scheduled_prefix_invariant hc k ho run.toWolfeScheduledPrefix
  have hstates : ∀ t ≤ N, ∃ (q n : ℕ) (hk : q + n = k) (F : Rows (Fin n)),
      run.corral t = {boxVertices c k ∅} ∪
        Set.range (fun j => boxVertices c k (fullSupport q n k hk (F.row j))) ∧
      run.point t = fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F) ∧
      ((‖run.point t‖ ^ 2 ≤ inner ℝ (o t (run.point t)) (run.point t)) ↔ q = 0) ∧
      (q = 0 ↔ t = N) := by
    intro t ht
    obtain ⟨q, n, hk, F, hC, hy⟩ := h.1 t ht
    have hstop : (‖run.point t‖ ^ 2 ≤ inner ℝ (o t (run.point t)) (run.point t)) ↔ q = 0 := by
      rw [hy]
      exact fixed_window_stopping_iff hc q n k hk F (ho t)
    refine ⟨q, n, hk, F, hC.trans (fixed_corral_literal c q n k hk F), hy, hstop, ?_⟩
    constructor
    · intro hq
      by_contra hn
      exact (not_le_of_gt (run.step t (lt_of_le_of_ne ht hn)).1) (hstop.mpr hq)
    · rintro rfl
      exact hstop.mp run.terminal
  refine ⟨?_, ?_, hstates, h.2, ?_⟩
  · rw [run.initial_corral, initial_vertices, Set.image_singleton, fixed_anchor_vertex]
  · rw [run.initial, initial_fixed_point]
    rfl
  · obtain ⟨q, n, hk, F, _, hy, _, hq⟩ := hstates N le_rfl
    have hzero : q = 0 := hq.mpr rfl
    subst q
    rw [hy, exponential_terminal hc, map_zero]

/-- Lemma `lem:windowchain`, including termination and existence.
Oracles may vary at every call, so tie choices need not be stationary. -/
theorem window_chain {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) :
    (∃ N < Fintype.card (StateCode k), Nonempty (WolfeScheduledRun o (boxVertices c k ∅) N)) ∧
    (∀ N (run : WolfeScheduledRun o (boxVertices c k ∅) N), IsWindowChain c k o N run) ∧
    (∀ (y : ℕ → EuclideanSpace ℝ (Fin k)) (C : ℕ → Set (EuclideanSpace ℝ (Fin k))) (m : ℕ → ℕ),
      y 0 = boxVertices c k ∅ → C 0 = {boxVertices c k ∅} →
      ¬ (∀ t, WolfeMajorCycle (o t) (C t) (y t) (C (t + 1)) (y (t + 1)) (m t))) :=
  ⟨scheduled_termination hc k ho, fun _ run => scheduled_run_chain hc k ho run,
    scheduled_no_infinite_execution hc k ho⟩

theorem stationary_run_chain {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N) :
    IsWindowChain c k (fun _ => o) N run.toScheduled :=
  scheduled_run_chain hc k (fun _ => ho) run.toScheduled

end
end SPLP.Window
