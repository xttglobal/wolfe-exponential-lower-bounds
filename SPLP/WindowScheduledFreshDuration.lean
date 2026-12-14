/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowScheduledTapeAdvance
import SPLP.WindowFinitePhase

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Restrict a global per-call word schedule to one finite phase tape.
The phase starts at call a and at global coordinate q. -/
def scheduledCoins (words : ℕ → ℕ → Bool) (q a n : ℕ) : CoinIndex n → Bool :=
  fun ti => words (a + ti.1.val) (q + ti.2.val)

theorem scheduledCoins_agreement (words : ℕ → ℕ → Bool) (q a n : ℕ)
    (F : Rows (Fin (n + 1))) (t : ℕ)
    (ht : t < duration n F (scheduledCoins words q a n)) :
    (coinTape n (scheduledCoins words q a n))[t]? =
      some (fun i => words (a + t) (q + i.val)) := by
  have hcap : t < 2 ^ n := lt_of_lt_of_le ht (sample_duration_bounds n F _).2
  simp [coinTape, List.getElem?_ofFn, hcap, scheduledCoins]

/-- Complete successive phases of a fixed global per-call schedule.
Advance the call index by the actual duration, never by the tape cap. -/
def scheduledRemainingCalls (words : ℕ → ℕ → Bool) :
    (q n a : ℕ) → Rows (Fin (n + 1)) → ℕ
  | 0, _, _, _ => 0
  | r + 1, n, a, F =>
      let w := scheduledCoins words (r + 1) a n
      let L := duration n F w
      L + scheduledRemainingCalls words r (n + 1) (a + L) (sample n F w).terminal.grow

/-- Every completed literal scheduled run has the exact duration of
the finite phase recursion. No independence or cost certificate is assumed. -/
theorem scheduled_remaining_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (words : ℕ → ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    (hw : ∀ t, RespectsWord c k (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c k ∅) N)
    (q n a : ℕ) (hk : q + (n + 1) = k) (F : Rows (Fin (n + 1))) (ha : a ≤ N)
    (hs : Represents c q (n + 1) k hk F (run.corral a) (run.point a)) :
    N = a + scheduledRemainingCalls words q n a F := by
  induction q generalizing n a with
  | zero =>
    have he : a = N := by
      by_contra hn
      have hlt : a < N := lt_of_le_of_ne ha hn
      have ht := (fixed_window_stopping_iff hc 0 (n + 1) k hk F (ho a)).mpr rfl
      rw [← hs.2] at ht
      exact (not_le_of_gt (run.step a hlt).1) ht
    simp [scheduledRemainingCalls, he]
  | succ r ih =>
    let w := scheduledCoins words (r + 1) a n
    have hk' : r + ((n + 1) + 1) = k := by omega
    have hnext := (sample_execution n F w).scheduled_advance hc r (n + 1) k hk hk'
      words ho hw run a ha hs (fun t ht => scheduledCoins_agreement words (r + 1) a n F t ht)
    have hi := ih (n + 1) (a + duration n F w) hk' (sample n F w).terminal.grow hnext.1 hnext.2
    simpa only [scheduledRemainingCalls, Nat.add_assoc] using hi

/-- Initial insertion followed by all natural phases, for every actual
completed run and every global schedule of counting words. -/
theorem scheduled_word_run_duration {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (words : ℕ → ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N) :
    N = 1 + scheduledRemainingCalls words k 0 1 Rows.empty.grow := by
  have hs : Represents c (k + 1) 0 (k + 1) (Nat.add_zero _) Rows.empty (run.corral 0) (run.point 0) := by
    constructor
    · rw [run.initial_corral, initial_vertices, Set.image_singleton, fixed_anchor_vertex]
    · exact run.initial.trans (initial_fixed_point c (k + 1)).symm
  have hlt := scheduled_before_terminal hc (Nat.add_zero (k + 1)) (by omega)
    Rows.empty ho run 0 (Nat.zero_le _) hs
  have he : fixedSupport Rows.empty (fun i : Fin 0 => words 0 (k + 1 + i.val)) = ∅ := by
    ext i
    exact Fin.elim0 i
  have hn := word_major_grow hc k 0 (k + 1) (Nat.add_zero _) rfl
    (words 0) Rows.empty he (hw 0) hs (run.step 0 hlt)
  exact scheduled_remaining_duration hc (k + 1) words ho hw run k 0 1 rfl Rows.empty.grow
    (Nat.succ_le_of_lt hlt) hn.2

theorem scheduled_fixedTieOracle_execution {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (words : ℕ → ℕ → Bool) :
    Nonempty (WolfeScheduledRun (fun t => fixedTieOracle c (k + 1) (words t))
      (boxVertices c (k + 1) ∅) (1 + scheduledRemainingCalls words k 0 1 Rows.empty.grow)) := by
  obtain ⟨N, _, ⟨run⟩⟩ := scheduled_termination hc (k + 1)
    (fun t => fixedTieOracle_linopt hc (k + 1) (words t))
  have he := scheduled_word_run_duration hc k words
    (fun t => fixedTieOracle_linopt hc (k + 1) (words t))
    (fun t => fixedTieOracle_respects hc (k + 1) (words t)) run
  rw [← he]
  exact ⟨run⟩

end
end SPLP.Window.Fresh
