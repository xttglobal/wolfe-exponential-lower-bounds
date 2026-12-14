/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FullCorrection

/-! Transfer of a certified trajectory to arbitrary exact retention policies.

This is the induction of the retention theorem. A `CertifiedTrajectory` is
an intermediate proof obligation, not a substitute for the explicit matching
and star constructions. In particular its history certificate must be proved
from those constructions (see `CounterHistory.lean`).
-/

namespace SPLP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite reference trajectory, including exact stopping tests and the
geometric certificate needed for transfer to other retention policies. -/
structure CertifiedTrajectory (oracle : E → E) (start : E) (N : ℕ) where
  point : ℕ → E
  corral : ℕ → Set E
  history : ℕ → Set E
  initial : point 0 = start
  history_initial : history 0 = {start}
  history_step : ∀ m < N, history (m + 1) = insert (oracle (point m)) (history m)
  corral_mem : ∀ m ≤ N, point m ∈ convexHull ℝ (corral m)
  history_optimal : ∀ m ≤ N, ∀ v ∈ history m, ‖point m‖ ^ 2 ≤ inner ℝ v (point m)
  improving : ∀ m < N, inner ℝ (oracle (point m)) (point m) < ‖point m‖ ^ 2
  terminal : ‖point N‖ ^ 2 ≤ inner ℝ (oracle (point N)) (point N)

/-- A run of exact correction over arbitrary retained subsets of its own
generated history. No agreement with the reference iterates is assumed. -/
structure ExactRetentionRun (oracle : E → E) (start : E) (N : ℕ) where
  point : ℕ → E
  retained : ℕ → Set E
  history : ℕ → Set E
  initial : point 0 = start
  history_initial : history 0 = {start}
  history_step : ∀ m < N, history (m + 1) = insert (oracle (point m)) (history m)
  retained_history : ∀ m ≤ N, retained m ⊆ history m
  point_mem : ∀ m < N, point (m + 1) ∈ convexHull ℝ (retained (m + 1))
  correction : ∀ m < N, ∀ v ∈ convexHull ℝ (retained (m + 1)),
    ‖point (m + 1)‖ ≤ ‖v‖

/-- Any policy between the reference corral and its own history has the same
completed iterates, histories, oracle outputs and exact stopping time.
The policy may depend arbitrarily on its past; only the sandwich is required. -/
theorem retention_trajectory {oracle : E → E} {start : E} {N : ℕ}
    (ref : CertifiedTrajectory oracle start N) (run : ExactRetentionRun oracle start N)
    (hcorral : ∀ m ≤ N, ref.corral m ⊆ run.retained m) :
    (∀ m ≤ N, run.point m = ref.point m ∧ run.history m = ref.history m) ∧
    (∀ m ≤ N, oracle (run.point m) = oracle (ref.point m)) ∧
    (∀ m < N, inner ℝ (oracle (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    ‖run.point N‖ ^ 2 ≤ inner ℝ (oracle (run.point N)) (run.point N) := by
  have hagree : ∀ m ≤ N, run.point m = ref.point m ∧ run.history m = ref.history m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨run.initial.trans ref.initial.symm,
        run.history_initial.trans ref.history_initial.symm⟩
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      obtain ⟨hpoint, hhistory⟩ := ih (by omega)
      have hnext : run.history (m + 1) = ref.history (m + 1) := by
        rw [run.history_step m hm', ref.history_step m hm', hpoint, hhistory]
      have hSH : run.retained (m + 1) ⊆ ref.history (m + 1) := by
        rw [← hnext]
        exact run.retained_history _ hm
      obtain ⟨hrefmem, _, hunique⟩ := sandwiched_retention
        (hcorral _ hm) hSH (ref.corral_mem _ hm) (ref.history_optimal _ hm)
      exact ⟨hunique _ (run.point_mem m hm') (run.correction m hm' _ hrefmem), hnext⟩
  refine ⟨hagree, ?_, ?_, ?_⟩
  · intro m hm
    rw [(hagree m hm).1]
  · intro m hm
    rw [(hagree m (by omega)).1]
    exact ref.improving m hm
  · rw [(hagree N le_rfl).1]
    exact ref.terminal

end SPLP
