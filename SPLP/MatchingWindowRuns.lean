/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingWindowGeometry
import SPLP.WolfeScheduledTransfer
import SPLP.WolfeTolerance

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

def pullbackPrefix {c : ℝ} {k : ℕ} {o : ℕ → Space k → Space k}
    (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) :
    WolfeScheduledPrefix (fun t => boxOracle k (o t)) (Window.boxVertices c k ∅) N :=
  (Block.transfer (0 : Fin k → ℝ)).pullbackScheduledPrefix (coordinates k) (coordinates_embed k)
    (fun t => oracle_correspondence (ho t)) run

theorem prefix_in_image {c : ℝ} {k : ℕ} {o : ℕ → Space k → Space k}
    (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) (t : ℕ) (ht : t ≤ N) :
    embed k (coordinates k (run.point t)) = run.point t ∧
      embed k '' (coordinates k '' run.corral t) = run.corral t := by
  have h := (Block.transfer (0 : Fin k → ℝ)).scheduled_prefix_in_image
    (coordinates k) (coordinates_embed k) (fun t => oracle_correspondence (ho t)) run t ht
  exact ⟨h.2, h.1⟩

theorem prefix_window {c : ℝ} (hc : 10 ≤ c) (k : ℕ) {o : ℕ → Space k → Space k}
    (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) (t : ℕ) (ht : t ≤ N) :
    ∃ (q n : ℕ) (hk : q + n = k) (F : Window.Rows (Fin n)),
      run.point t = embed k (Window.fixedCoordinates q n k hk
        (Window.point (Window.prefixWidths c q) (Window.windowWidths c q n) F)) := by
  obtain ⟨q, n, hk, F, _, hy⟩ :=
    (Window.scheduled_prefix_invariant hc k (fun t => boxOracle_linopt (by linarith) k (ho t))
      (pullbackPrefix ho run)).1 t ht
  refine ⟨q, n, hk, F, ?_⟩
  rw [← (prefix_in_image ho run t ht).1]
  exact congrArg (embed k) hy

theorem gap_at_embed {c : ℝ} {k : ℕ} {o : Space k → Space k} (ho : IsBaseLinopt c k o)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖embed k x‖ ^ 2 - inner ℝ (o (embed k x)) (embed k x) =
      2 * (‖x‖ ^ 2 - inner ℝ (boxOracle k o x) x) := by
  rw [oracle_correspondence ho, embed_norm_sq, embed_inner]
  ring

theorem prefix_gap_dichotomy {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) (t : ℕ) (ht : t ≤ N) :
    run.point t = 0 ∨
      (c + 1 < ‖run.point t‖ ^ 2 - inner ℝ (o t (run.point t)) (run.point t) ∧
        (1 / 4 : ℝ) < (1 / 2 : ℝ) * ‖run.point t‖ ^ 2) := by
  obtain ⟨q, n, hk, F, hy⟩ := prefix_window hc k ho run t ht
  by_cases hq : q = 0
  · subst q
    left
    rw [hy, Window.exponential_terminal hc, map_zero, embed_zero]
  · right
    have hg := Window.fixed_window_gap hc (Nat.pos_of_ne_zero hq) n k hk F
      (boxOracle_linopt (by linarith) k (ho t))
    rw [hy, gap_at_embed (ho t), embed_norm_sq]
    exact ⟨hg.1, by nlinarith only [hg.2]⟩

theorem prefix_nonterminal_gaps {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (start c k) N) (t : ℕ) (ht : t < N) :
    c + 1 < linearOracleGap (basePolytope (setFunction c k)) (run.point t) ∧
      (1 / 4 : ℝ) < (1 / 2 : ℝ) * ‖run.point t‖ ^ 2 := by
  rw [linearOracleGap_eq (ho t (run.point t)).1.1 (ho t (run.point t)).2]
  rcases prefix_gap_dichotomy hc k ho run t ht.le with hz | hg
  · have hh := (run.step t ht).1
    rw [hz] at hh
    exfalso
    simpa using hh
  · exact hg

theorem termination {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) :
    ∃ N < Fintype.card (Window.StateCode k), Nonempty (WolfeScheduledRun o (start c k) N) := by
  obtain ⟨N, hN, ⟨run⟩⟩ := Window.scheduled_termination hc k
    (fun t => boxOracle_linopt (by linarith) k (ho t))
  exact ⟨N, hN, ⟨(Block.transfer (0 : Fin k → ℝ)).mapScheduledRun
    (fun t => oracle_correspondence (ho t)) run⟩⟩

theorem run_terminal_zero {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → Space k → Space k} (ho : ∀ t, IsBaseLinopt c k (o t)) {N : ℕ}
    (run : WolfeScheduledRun o (start c k) N) : run.point N = 0 := by
  rcases prefix_gap_dichotomy hc k ho run.toWolfeScheduledPrefix N le_rfl with hz | hg
  · exact hz
  · have hh := run.terminal
    nlinarith only [hg.1, hh, hc]

theorem minimum_objective_zero {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    IsLeast ((fun y : Space k => (1 / 2 : ℝ) * ‖y‖ ^ 2) '' basePolytope (setFunction c k)) 0 := by
  refine ⟨⟨0, zero_mem_base hc k, by simp⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  positivity

end
end SPLP.MatchingWindow
