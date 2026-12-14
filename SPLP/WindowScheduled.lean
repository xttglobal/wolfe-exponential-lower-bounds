/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTransition
import SPLP.WolfeOracleSchedule

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem scheduled_prefix_invariant {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    {N : ℕ} (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) :
    (∀ t ≤ N, IsWindowState c k (run.corral t) (run.point t)) ∧
    (∀ t < N, IsWindowTransition c k (o t) (run.corral t) (run.point t)
      (run.corral (t + 1)) (run.point (t + 1)) (run.minorCount t)) := by
  have hs : ∀ t ≤ N, IsWindowState c k (run.corral t) (run.point t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [run.initial, run.initial_corral]
      exact initial_window_state c k
    | succ t ih =>
      intro ht
      exact (window_state_step hc k (ho t) (ih (by omega)) (run.step t (by omega))).1
  exact ⟨hs, fun t ht => actual_window_transition hc k (ho t) (hs t ht.le) (run.step t ht)⟩

theorem scheduled_prefix_norm_lt {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    {N : ℕ} (run : WolfeScheduledPrefix o (boxVertices c k ∅) N)
    (a b : ℕ) (hab : a < b) (hb : b ≤ N) : ‖run.point b‖ < ‖run.point a‖ := by
  have hs := (scheduled_prefix_invariant hc k ho run).1
  induction b with
  | zero => omega
  | succ b ih =>
    have ht := window_major_norm_lt hc k (ho b) (hs b (by omega)) (run.step b (by omega))
    by_cases he : a = b
    · subst a
      exact ht
    · exact ht.trans (ih (by omega) (by omega))

theorem scheduled_prefix_bound {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    {N : ℕ} (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) :
    N < Fintype.card (StateCode k) := by
  have hs := (scheduled_prefix_invariant hc k ho run).1
  choose encode hencode using fun t : Fin (N + 1) => window_has_code (hs t.val (by omega))
  have hinj : Function.Injective encode := by
    intro a b he
    have hp : run.point a.val = run.point b.val := by rw [← hencode a, ← hencode b, he]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · have ht := scheduled_prefix_norm_lt hc k ho run a.val b.val hab (by omega)
      rw [hp] at ht
      exact lt_irrefl _ ht
    · have ht := scheduled_prefix_norm_lt hc k ho run b.val a.val hba (by omega)
      rw [hp] at ht
      exact lt_irrefl _ ht
  have hh := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_fin] at hh
  omega

theorem scheduled_no_infinite_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    (y : ℕ → EuclideanSpace ℝ (Fin k)) (C : ℕ → Set (EuclideanSpace ℝ (Fin k))) (m : ℕ → ℕ)
    (hy : y 0 = boxVertices c k ∅) (hC : C 0 = {boxVertices c k ∅}) :
    ¬ (∀ t, WolfeMajorCycle (o t) (C t) (y t) (C (t + 1)) (y (t + 1)) (m t)) := by
  intro hstep
  let run : WolfeScheduledPrefix o (boxVertices c k ∅) (Fintype.card (StateCode k)) :=
    ⟨y, C, m, hy, hC, fun t _ => hstep t⟩
  exact lt_irrefl _ (scheduled_prefix_bound hc k ho run)

theorem scheduled_termination {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) :
    ∃ N < Fintype.card (StateCode k), Nonempty (WolfeScheduledRun o (boxVertices c k ∅) N) := by
  have hzero : Nonempty (WolfeScheduledPrefix o (boxVertices c k ∅) 0) :=
    ⟨⟨fun _ => boxVertices c k ∅, fun _ => {boxVertices c k ∅}, fun _ => 0,
      rfl, rfl, fun t ht => (Nat.not_lt_zero t ht).elim⟩⟩
  have hbad : ∃ N, ¬Nonempty (WolfeScheduledPrefix o (boxVertices c k ∅) N) := by
    refine ⟨Fintype.card (StateCode k), ?_⟩
    rintro ⟨run⟩
    exact lt_irrefl _ (scheduled_prefix_bound hc k ho run)
  let M := Nat.find hbad
  have hM : ¬Nonempty (WolfeScheduledPrefix o (boxVertices c k ∅) M) := Nat.find_spec hbad
  have hMpos : 0 < M := by
    by_contra hn
    have he : M = 0 := by omega
    rw [he] at hM
    exact hM hzero
  have hprev : Nonempty (WolfeScheduledPrefix o (boxVertices c k ∅) (M - 1)) := by
    by_contra hn
    exact Nat.find_min hbad (show M - 1 < M by omega) hn
  obtain ⟨run⟩ := hprev
  have hstop : ‖run.point (M - 1)‖ ^ 2 ≤ inner ℝ (o (M - 1) (run.point (M - 1))) (run.point (M - 1)) := by
    by_contra hn
    obtain ⟨C, y, m, hstep⟩ := window_major_exists hc k (ho (M - 1))
      ((scheduled_prefix_invariant hc k ho run).1 _ le_rfl) (lt_of_not_ge hn)
    have he : M - 1 + 1 = M := by omega
    have hex := run.append hstep
    rw [he] at hex
    exact hM ⟨hex⟩
  exact ⟨M - 1, scheduled_prefix_bound hc k ho run, ⟨⟨run, hstop⟩⟩⟩

end
end SPLP.Window
