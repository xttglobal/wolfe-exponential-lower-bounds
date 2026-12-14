/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshCallState
import SPLP.WindowScheduledFreshDuration

namespace SPLP.Window.Fresh.CallState
noncomputable section
open scoped Classical

def RepresentsState {k : ℕ} (c : ℝ) (s : CallState k)
    (C : Set (EuclideanSpace ℝ (Fin k))) (y : EuclideanSpace ℝ (Fin k)) : Prop :=
  Represents c s.q (s.n + 1) k s.shape s.rows C y

/-- The call-state update is the actual major-cycle update for every
word-respecting oracle, including arbitrary legal internal choices. -/
theorem step_represents {c : ℝ} (hc : 10 ≤ c) {k : ℕ} (s : CallState k)
    (hq : 0 < s.q) (τ : ℕ → Bool)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hw : RespectsWord c k τ o)
    {C D : Set (EuclideanSpace ℝ (Fin k))} {y z : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hs : RepresentsState c s C y) (hr : WolfeMajorCycle o C y D z m) :
    RepresentsState c (step s (fun i => τ i.val)) D z := by
  rcases s with ⟨q, n, F, hk, a⟩
  cases q with
  | zero => simp at hq
  | succ q =>
    let word : Fin (n + 1) → Bool := fun i => τ (q + 1 + i.val)
    by_cases he : fixedSupport F word = ∅
    · have hk' : q + ((n + 1) + 1) = k := by omega
      have h := word_major_grow hc q (n + 1) k hk hk' τ F he hw hs hr
      dsimp only [word] at he
      dsimp only [step]
      rw [dif_pos (show fixedSupport F (FiniteCoins.restrictWindowWord (q + 1) (n + 1) k hk
        (fun i => τ i.val)) = ∅ from he)]
      exact h.2
    · have h := word_major_replace hc hk (by omega) τ F (pivot F word he)
        (pivot_mem F word he) (pivot_max F word he) hw hs hr
      dsimp only [word] at he
      dsimp only [step]
      rw [dif_neg (show fixedSupport F (FiniteCoins.restrictWindowWord (q + 1) (n + 1) k hk
        (fun i => τ i.val)) ≠ ∅ from he)]
      exact h.2

theorem initial_represents {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (words : ℕ → ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N) :
    1 ≤ N ∧ RepresentsState c (initial k) (run.corral 1) (run.point 1) := by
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
  exact ⟨Nat.succ_le_of_lt hlt, hn.2⟩

/-- Before termination, the finite iterator follows the actual completed
corrals and points and counts exactly the actual major cycles. -/
theorem follow_represents {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (words : ℕ → ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N)
    (t : ℕ) (ht : t + 1 ≤ N) :
    (follow (initial k) (fun j i => words (j + 1) i.val) t).cost = t + 1 ∧
      RepresentsState c (follow (initial k) (fun j i => words (j + 1) i.val) t)
        (run.corral (t + 1)) (run.point (t + 1)) := by
  induction t with
  | zero => exact ⟨rfl, (initial_represents hc k words ho hw run).2⟩
  | succ t ih =>
    have hi := ih (by omega)
    let s := follow (initial k) (fun j i => words (j + 1) i.val) t
    have hr := run.step (t + 1) (by omega)
    have hq : 0 < s.q := by
      by_contra hn
      have hz : s.q = 0 := by omega
      have hstop := (fixed_window_stopping_iff hc s.q (s.n + 1) (k + 1) s.shape s.rows (ho (t + 1))).mpr hz
      rw [← hi.2.2] at hstop
      exact (not_le_of_gt hr.1) hstop
    rw [follow_succ]
    exact ⟨by rw [step_cost _ hq, hi.1], step_represents hc s hq (words (t + 1)) (hw (t + 1)) hi.2 hr⟩

/-- After the actual run stops, padding words leave both its terminal
state and its exact duration unchanged. -/
theorem follow_terminal {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (words : ℕ → ℕ → Bool)
    {o : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (ho : ∀ t, IsVertexLinopt (boxVertices c (k + 1)) (o t))
    (hw : ∀ t, RespectsWord c (k + 1) (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c (k + 1) ∅) N)
    (H : ℕ) (hH : N ≤ H + 1) :
    (follow (initial k) (fun j i => words (j + 1) i.val) H).cost = N ∧
      (follow (initial k) (fun j i => words (j + 1) i.val) H).q = 0 := by
  have hp := (initial_represents hc k words ho hw run).1
  have hm : N - 1 + 1 = N := by omega
  have hi := follow_represents hc k words ho hw run (N - 1) (by omega)
  let s := follow (initial k) (fun j i => words (j + 1) i.val) (N - 1)
  have hs : RepresentsState c s (run.corral N) (run.point N) := by
    simpa only [hm] using hi.2
  have hz : s.q = 0 := by
    have hstop := run.terminal
    rw [hs.2] at hstop
    exact (fixed_window_stopping_iff hc s.q (s.n + 1) (k + 1) s.shape s.rows (ho N)).mp hstop
  have he := follow_absorbing_after (initial k) (fun j i => words (j + 1) i.val)
    (N - 1) (H - (N - 1)) hz
  have ht : N - 1 + (H - (N - 1)) = H := by omega
  rw [ht] at he
  rw [he]
  exact ⟨by simpa only [hm] using hi.1, hz⟩

end
end SPLP.Window.Fresh.CallState
