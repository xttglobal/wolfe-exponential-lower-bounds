/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTerminal
import SPLP.CounterGenerated
import SPLP.RetentionTrajectory

namespace SPLP.Counter
noncomputable section

/-- The manuscript's corral, as a set of actual box vertices. -/
def corralSet (c : ℝ) (b m : ℕ) : Set (EuclideanSpace ℝ (Fin (b + 1))) :=
  vertex (widths c b) '' (↑(corralFamily b m) : Set (Finset (Fin (b + 1))))

theorem corralSet_subset_history (c : ℝ) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    corralSet c b m ⊆ history (widths c b) m := by
  rintro v ⟨S, hS, rfl⟩
  rcases corralFamily_generated hm hS with rfl | ⟨t, ht, heq⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t, ht, by rw [heq]⟩

theorem closedPoint_mem_corralSet {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    closedPoint c b m ∈ convexHull ℝ (corralSet c b m) := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · rw [corralSet, ← activeCorral_range c hlt]
    exact closedPoint_mem_corral hc hlt
  · rw [closedPoint_terminal, corralSet, ← terminalCorral_range]
    exact terminal_mem_corral hc b

theorem history_zero (c : ℝ) (b : ℕ) : history (widths c b) 0 = {vertex (widths c b) ∅} := by
  ext v
  simp [history]

theorem history_succ (c : ℝ) (b m : ℕ) :
    history (widths c b) (m + 1) =
      insert (vertex (widths c b) (entering b m)) (history (widths c b) m) := by
  ext v
  simp only [history, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact Or.inr (Or.inl h)
    · by_cases htm : t = m
      · exact Or.inl (by simpa [htm] using h)
      · exact Or.inr (Or.inr ⟨t, by omega, h⟩)
  · rintro (h | h | ⟨t, ht, h⟩)
    · exact Or.inr ⟨m, by omega, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, by omega, h⟩

/-- The explicit counter now discharges every geometric and stopping obligation
of the abstract retention theorem, including the terminal state. -/
def counterTrajectory {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    CertifiedTrajectory (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b) where
  point := closedPoint c b
  corral := corralSet c b
  history := history (widths c b)
  initial := closedPoint_initial c b
  history_initial := history_zero c b
  history_step := by
    intro m hm
    rw [closedPoint_oracle hc hm]
    exact history_succ c b m
  corral_mem := fun _ hm => closedPoint_mem_corralSet hc hm
  history_optimal := fun _ hm => closedPoint_history_optimal_le hc hm
  improving := fun _ hm => closedPoint_improving hc hm
  terminal := by simp

/-- Unique exact correction on the entire generated history, with no assumed
optimality or corral-membership certificate. -/
theorem closedPoint_fullCorrection {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    closedPoint c b m ∈ convexHull ℝ (history (widths c b) m) ∧
    (∀ v ∈ convexHull ℝ (history (widths c b) m), ‖closedPoint c b m‖ ≤ ‖v‖) ∧
    (∀ v ∈ convexHull ℝ (history (widths c b) m),
      ‖v‖ ≤ ‖closedPoint c b m‖ → v = closedPoint c b m) :=
  sandwiched_retention (corralSet_subset_history c hm) (Set.Subset.refl _)
    (closedPoint_mem_corralSet hc hm) (closedPoint_history_optimal_le hc hm)

/-- Existence of the exact permanent-memory run on the explicit box. -/
def permanentMemoryRun {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    ExactRetentionRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b) where
  point := closedPoint c b
  retained := history (widths c b)
  history := history (widths c b)
  initial := closedPoint_initial c b
  history_initial := history_zero c b
  history_step := (counterTrajectory hc b).history_step
  retained_history := fun _ _ => Set.Subset.refl _
  point_mem := fun _ hm => (closedPoint_fullCorrection hc (by omega)).1
  correction := fun _ hm => (closedPoint_fullCorrection hc (by omega)).2.1

/-- Every exact correction policy retaining the explicit corral has identical
completed iterates and exactly `2^b` improving calls on the box. The run is
otherwise arbitrary and can choose its retained set from its entire past. -/
theorem box_retention_universality {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b))
    (hcorral : ∀ m ≤ 2 ^ b, corralSet c b m ⊆ run.retained m) :
    (∀ m ≤ 2 ^ b, run.point m = closedPoint c b m ∧ run.history m = history (widths c b) m) ∧
    (∀ m ≤ 2 ^ b, boxOracle c b (run.point m) = boxOracle c b (closedPoint c b m)) ∧
    (∀ m < 2 ^ b, inner ℝ (boxOracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (boxOracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) :=
  retention_trajectory (counterTrajectory hc b) run hcorral

/-- Full-memory correction is forced to follow the counter. Equality of the
run's histories with the explicit histories is proved by induction, not assumed. -/
theorem box_permanentMemory_universality {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, run.retained m = run.history m) :
    ∀ m ≤ 2 ^ b, run.point m = closedPoint c b m ∧ run.history m = history (widths c b) m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨run.initial.trans (closedPoint_initial c b).symm,
      run.history_initial.trans (history_zero c b).symm⟩
  | succ m ih =>
    intro hm
    have hm' : m < 2 ^ b := by omega
    obtain ⟨hx, hH⟩ := ih (by omega)
    have hnext : run.history (m + 1) = history (widths c b) (m + 1) := by
      rw [run.history_step m hm', hx, hH, closedPoint_oracle hc hm', history_succ]
    have hret : run.retained (m + 1) = history (widths c b) (m + 1) :=
      (hfull _ hm).trans hnext
    have hmem := run.point_mem m hm'
    have hmin := run.correction m hm'
    rw [hret] at hmem hmin
    exact ⟨(closedPoint_fullCorrection hc hm).2.2 _ hmem
      (hmin _ (closedPoint_fullCorrection hc hm).1), hnext⟩

/-- Permanent-memory correction has precisely `2^b` strictly improving oracle
calls, followed by a failed improvement test. This applies to every run,
not just the explicit witness constructed by `permanentMemoryRun`. -/
theorem box_permanentMemory_stopping {c : ℝ} (hc : 3 ≤ c) {b : ℕ}
    (run : ExactRetentionRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, run.retained m = run.history m) :
    (∀ m < 2 ^ b, inner ℝ (boxOracle c b (run.point m)) (run.point m) < ‖run.point m‖ ^ 2) ∧
    run.point (2 ^ b) = 0 ∧
    ‖run.point (2 ^ b)‖ ^ 2 ≤ inner ℝ (boxOracle c b (run.point (2 ^ b))) (run.point (2 ^ b)) := by
  have hagree := box_permanentMemory_universality hc run hfull
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [(hagree m (by omega)).1]
    exact closedPoint_improving hc hm
  · simpa using (hagree (2 ^ b) le_rfl).1
  · rw [(hagree (2 ^ b) le_rfl).1]
    simp

end
end SPLP.Counter
