/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingTheorem
import SPLP.RetentionAffineTransfer

/-! Permanent memory and corral-sandwich retention on the specified matching
base polytope, compared with arbitrary actual Wolfe executions. -/

namespace SPLP.Matching
noncomputable section
open Counter

def certifiedTrajectory {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    CertifiedTrajectory (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b) :=
  (Block.transfer (0 : Fin (b + 1) → ℝ)).mapCertifiedTrajectory
    (oracle_pointMap c b) (counterTrajectory hc b)

theorem corral_subset_history {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ∀ m ≤ 2 ^ b, (certifiedTrajectory hc b).corral m ⊆ (certifiedTrajectory hc b).history m := by
  intro m hm
  exact Set.image_mono (Counter.corralSet_subset_history c hm)

/-- The matching iterate minimizes over its entire actual generated history. -/
theorem history_minimum {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    pointMap b (closedPoint c b m) ∈ convexHull ℝ (pointMap b '' history (widths c b) m) ∧
    (∀ v ∈ convexHull ℝ (pointMap b '' history (widths c b) m),
      ‖pointMap b (closedPoint c b m)‖ ≤ ‖v‖) ∧
    (∀ v ∈ convexHull ℝ (pointMap b '' history (widths c b) m),
      ‖v‖ ≤ ‖pointMap b (closedPoint c b m)‖ → v = pointMap b (closedPoint c b m)) :=
  sandwiched_retention (corral_subset_history hc b m hm) (Set.Subset.refl _)
    ((certifiedTrajectory hc b).corral_mem m hm) ((certifiedTrajectory hc b).history_optimal m hm)

/-- Existence of permanent-memory correction on the actual matching instance. -/
def permanentMemoryRun {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ExactRetentionRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b) :=
  (certifiedTrajectory hc b).permanentMemoryRun (corral_subset_history hc b)

theorem permanentMemory_agreement {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, run.retained m = run.history m) :
    (∀ m ≤ 2 ^ b, run.point m = pointMap b (closedPoint c b m) ∧
      run.history m = pointMap b '' history (widths c b) m) ∧
    (∀ m < 2 ^ b, inner ℝ (oracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    run.point (2 ^ b) = 0 ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (oracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) := by
  have ha := permanentMemory_trajectory (certifiedTrajectory hc b) (corral_subset_history hc b) run hfull
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro m hm
    rw [(ha m hm.le).1]
    exact (certifiedTrajectory hc b).improving m hm
  · rw [(ha (2 ^ b) le_rfl).1]
    change pointMap b (closedPoint c b (2 ^ b)) = 0
    rw [closedPoint_terminal, pointMap_zero]
  · rw [(ha (2 ^ b) le_rfl).1]
    exact (certifiedTrajectory hc b).terminal

/-- Every permitted retention policy has the same completed iterates as
arbitrary actual Wolfe, with the same strict and terminal oracle tests. -/
theorem retention_matches_wolfe {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (wolfe : WolfeRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) N)
    (run : ExactRetentionRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b))
    (hcorral : ∀ m ≤ 2 ^ b, wolfe.corral m ⊆ run.retained m) :
    N = 2 ^ b ∧ (∀ m ≤ 2 ^ b, run.point m = wolfe.point m) ∧
    (∀ m < 2 ^ b, inner ℝ (oracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (oracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) := by
  obtain ⟨hN, hp, _, _⟩ := (wolfe_exact hc b).2 N wolfe
  have hc' : ∀ m ≤ 2 ^ b, (certifiedTrajectory hc b).corral m ⊆ run.retained m := by
    intro m hm
    have hC := (hp m (by omega)).2
    change pointMap b '' corralSet c b m ⊆ run.retained m
    rw [← hC]
    exact hcorral m hm
  have ha := retention_trajectory (certifiedTrajectory hc b) run hc'
  refine ⟨hN, ?_, ha.2.2.1, ha.2.2.2⟩
  intro m hm
  exact (ha.1 m hm).1.trans (hp m (by omega)).1.symm

theorem permanentMemory_matches_wolfe {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (wolfe : WolfeRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) N)
    (run : ExactRetentionRun (oracle c b) (pointMap b (vertex (widths c b) ∅)) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, run.retained m = run.history m) :
    N = 2 ^ b ∧ ∀ m ≤ 2 ^ b, run.point m = wolfe.point m := by
  obtain ⟨hN, hp, _, _⟩ := (wolfe_exact hc b).2 N wolfe
  have ha := (permanentMemory_agreement hc run hfull).1
  exact ⟨hN, fun m hm => (ha m hm).1.trans (hp m (by omega)).1.symm⟩

/-- Retention universality for the actual sorted greedy oracle, for every
allowed ground-set order. All construction hypotheses have been discharged. -/
theorem orderBased_retention {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j))
    (wolfe : WolfeRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) N)
    (run : ExactRetentionRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b))
    (hcorral : ∀ m ≤ 2 ^ b, wolfe.corral m ⊆ run.retained m) :
    N = 2 ^ b ∧ (∀ m ≤ 2 ^ b, run.point m = wolfe.point m) ∧
    (∀ m < 2 ^ b, inner ℝ (orderOracle c b tie (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (orderOracle c b tie (run.point (2 ^ b))) (run.point (2 ^ b)) := by
  have heq := orderOracle_eq c b tie hinj htie
  revert wolfe run
  rw [heq]
  exact fun wolfe run hcorral => retention_matches_wolfe hc wolfe run hcorral

end
end SPLP.Matching
