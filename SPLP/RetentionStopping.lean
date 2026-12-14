/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RetentionAffineTransfer

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A completed execution of exact retained-hull correction, including the
strict improving tests and the actual stopping test. Its duration is free. -/
structure CompletedRetentionRun (oracle : E → E) (start : E) (N : ℕ)
    extends ExactRetentionRun oracle start N where
  improving : ∀ m < N, inner ℝ (oracle (point m)) (point m) < ‖point m‖ ^ 2
  terminal : ‖point N‖ ^ 2 ≤ inner ℝ (oracle (point N)) (point N)

/-- Compare prefixes before deriving the duration. No common horizon or
agreement of previously generated histories is assumed. -/
theorem retention_prefix {oracle : E → E} {start : E} {M N : ℕ}
    (ref : CertifiedTrajectory oracle start M) (run : ExactRetentionRun oracle start N)
    (hcover : ∀ m ≤ N, m ≤ M → run.history m = ref.history m → ref.corral m ⊆ run.retained m) :
    ∀ m, m ≤ N → m ≤ M → run.point m = ref.point m ∧ run.history m = ref.history m := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨run.initial.trans ref.initial.symm, run.history_initial.trans ref.history_initial.symm⟩
  | succ m ih =>
    intro hmN hmM
    obtain ⟨hp, hH⟩ := ih (by omega) (by omega)
    have hnext : run.history (m + 1) = ref.history (m + 1) := by
      rw [run.history_step m (by omega), ref.history_step m (by omega), hp, hH]
    have hSH : run.retained (m + 1) ⊆ ref.history (m + 1) := by
      rw [← hnext]
      exact run.retained_history _ hmN
    have hmin := sandwiched_retention (hcover _ hmN hmM hnext) hSH
      (ref.corral_mem _ hmM) (ref.history_optimal _ hmM)
    exact ⟨hmin.2.2 _ (run.point_mem m (by omega)) (run.correction m (by omega) _ hmin.1), hnext⟩

/-- Stopping tests force equality of durations once the common prefix has
been identified. This excludes both premature and late stopping. -/
theorem retention_duration_eq {oracle : E → E} {start : E} {M N : ℕ}
    (ref : CertifiedTrajectory oracle start M) (run : CompletedRetentionRun oracle start N)
    (hp : ∀ m, m ≤ N → m ≤ M → run.point m = ref.point m) : N = M := by
  by_cases hNM : N < M
  · have ht := run.terminal
    rw [hp N le_rfl hNM.le] at ht
    exact ((ref.improving N hNM).not_ge ht).elim
  · have hMN : M ≤ N := by omega
    by_contra hne
    have hi := run.improving M (by omega)
    rw [hp M hMN le_rfl] at hi
    exact hi.not_ge ref.terminal

theorem completedRetention_agreement {oracle : E → E} {start : E} {M N : ℕ}
    (ref : CertifiedTrajectory oracle start M) (run : CompletedRetentionRun oracle start N)
    (hcorral : ∀ m ≤ N, m ≤ M → ref.corral m ⊆ run.retained m) :
    N = M ∧ (∀ m ≤ N, run.point m = ref.point m ∧ run.history m = ref.history m) ∧
      (∀ m ≤ N, oracle (run.point m) = oracle (ref.point m)) := by
  have hp := retention_prefix ref run.toExactRetentionRun (fun m hmN hmM _ => hcorral m hmN hmM)
  have hN := retention_duration_eq ref run (fun m hmN hmM => (hp m hmN hmM).1)
  refine ⟨hN, fun m hm => hp m hm (by omega), ?_⟩
  intro m hm
  rw [(hp m hm (by omega)).1]

theorem completedPermanentMemory_agreement {oracle : E → E} {start : E} {M N : ℕ}
    (ref : CertifiedTrajectory oracle start M) (hCH : ∀ m ≤ M, ref.corral m ⊆ ref.history m)
    (run : CompletedRetentionRun oracle start N) (hfull : ∀ m ≤ N, run.retained m = run.history m) :
    N = M ∧ (∀ m ≤ N, run.point m = ref.point m ∧ run.history m = ref.history m) ∧
      (∀ m ≤ N, oracle (run.point m) = oracle (ref.point m)) := by
  have hp := retention_prefix ref run.toExactRetentionRun (by
    intro m hmN hmM hH
    rw [hfull m hmN, hH]
    exact hCH m hmM)
  have hN := retention_duration_eq ref run (fun m hmN hmM => (hp m hmN hmM).1)
  refine ⟨hN, fun m hm => hp m hm (by omega), ?_⟩
  intro m hm
  rw [(hp m hm (by omega)).1]

def CertifiedTrajectory.completedPermanentMemoryRun {oracle : E → E} {start : E} {N : ℕ}
    (ref : CertifiedTrajectory oracle start N) (hCH : ∀ m ≤ N, ref.corral m ⊆ ref.history m) :
    CompletedRetentionRun oracle start N where
  toExactRetentionRun := ref.permanentMemoryRun hCH
  improving := ref.improving
  terminal := ref.terminal

end
end SPLP
