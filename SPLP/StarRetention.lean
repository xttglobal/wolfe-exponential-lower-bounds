/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarCounterPoints
import SPLP.RetentionAffineTransfer

/-! Exact retention trajectories in star coordinates. The base-polytope and
actual Wolfe identifications are proved in `StarBase`, `StarRun` and `GraphRetention`. -/

namespace SPLP.Star
noncomputable section
open Counter

theorem point_initial (c : ℝ) (b : ℕ) : point c b 0 = embedding (vertex (widths c b) ∅) := by
  rw [point, closedPoint_initial, start_eq_ones, transformedPoint_ones]

@[simp] theorem point_terminal (c : ℝ) (b : ℕ) : point c b (2 ^ b) = 0 := by
  simp [point]

def certifiedTrajectory {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    CertifiedTrajectory (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b) where
  point := point c b
  corral := corral c b
  history m := embedding '' history (widths c b) m
  initial := point_initial c b
  history_initial := by rw [history_zero, Set.image_singleton]
  history_step m hm := by rw [history_succ, Set.image_insert_eq, oracle_point hc hm]
  corral_mem _ hm := point_mem_corral hc hm
  history_optimal _ hm := point_history_optimal hc hm
  improving _ hm := point_improving hc hm
  terminal := by simp

theorem corral_subset_history {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ∀ m ≤ 2 ^ b, (certifiedTrajectory hc b).corral m ⊆ (certifiedTrajectory hc b).history m := by
  intro m hm
  exact Set.image_mono (Counter.corralSet_subset_history c hm)

def permanentMemoryRun {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ExactRetentionRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b) :=
  (certifiedTrajectory hc b).permanentMemoryRun (corral_subset_history hc b)

/-- Every star-coordinate exact full-memory run follows the explicit
transformed counter, with exactly the exponential number of improving calls. -/
theorem permanentMemory_agreement {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, run.retained m = run.history m) :
    (∀ m ≤ 2 ^ b, run.point m = point c b m ∧ run.history m = embedding '' history (widths c b) m) ∧
    (∀ m < 2 ^ b, inner ℝ (oracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    run.point (2 ^ b) = 0 ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (oracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) := by
  have ha := permanentMemory_trajectory (certifiedTrajectory hc b) (corral_subset_history hc b) run hfull
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro m hm
    rw [(ha m hm.le).1]
    exact point_improving hc hm
  · rw [(ha (2 ^ b) le_rfl).1]
    exact point_terminal c b
  · rw [(ha (2 ^ b) le_rfl).1]
    exact (certifiedTrajectory hc b).terminal

theorem retention_agreement {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b))
    (hcorral : ∀ m ≤ 2 ^ b, corral c b m ⊆ run.retained m) :
    (∀ m ≤ 2 ^ b, run.point m = point c b m ∧ run.history m = embedding '' history (widths c b) m) ∧
    (∀ m ≤ 2 ^ b, oracle c b (run.point m) = oracle c b (point c b m)) ∧
    (∀ m < 2 ^ b, inner ℝ (oracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (oracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) :=
  retention_trajectory (certifiedTrajectory hc b) run hcorral

end
end SPLP.Star
