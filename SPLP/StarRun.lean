/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarMinorCycle
import SPLP.StarRetention

namespace SPLP.Star
noncomputable section
open Counter

theorem star_major_exists {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ WolfeMajorCycle (oracle c b) (corral c b m) (point c b m)
      (corral c b (m + 1)) (point c b (m + 1)) n := by
  obtain ⟨B, u, n, hrun, hn1, hn2, hC, hy⟩ := (star_minor_cycle hc hm).1
  refine ⟨n, hn1, hn2, point_improving hc hm,
    CycleIndex b m, inferInstance, inferInstance, cycleVertices c b m, cycleWarm c b m,
    B, u, ?_, cycle_affineIndependent hc hm, cycleWarm_nonneg hc hm,
    cycleWarm_sum c hm, cycleWarm_combination hc hm, ?_, ?_, hrun, hC, hy⟩
  · rw [oracle_point hc hm]
    exact cycle_range c hm
  · intro i hi
    have heq : i = none := (cycle_affineIndependent hc hm).injective (by
      simpa only [oracle_point hc hm, cycleVertices, Function.comp_apply,
        enlargedVertices, Option.elim_none] using hi)
    subst i
    exact cycleWarm_none c b m
  · intro i hi
    cases i with
    | none => exact (hi (oracle_point hc hm).symm).elim
    | some j => exact cycleWarm_some_pos hc hm j

/-- Every actual major cycle can be expressed in the canonical enlarged
vertex listing, preserving its physical output and exact projection count. -/
theorem star_major_reindexed {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {C' : Set (Space (Fin (b + 1)))} {y' : Space (Fin (b + 1))} {n : ℕ}
    (run : WolfeMajorCycle (oracle c b) (corral c b m) (point c b m) C' y' n) :
    ∃ B u, MinorCorrection (cycleVertices c b m) Finset.univ (cycleWarm c b m) B u n ∧
      maintainedSet (cycleVertices c b m) B = C' ∧
      weightedPoint (cycleVertices c b m) B u = y' := by
  obtain ⟨_, ι, hι, hdec, p, w, B, u, hrange, hp, _, hsum, hpoint, _, _, hrun, hC, hy⟩ := run
  have hr : Set.range p = Set.range (cycleVertices c b m) := by
    rw [hrange, oracle_point hc hm, cycle_range c hm]
  obtain ⟨e, he⟩ := exists_reindex_of_range_eq hp.injective (cycle_affineIndependent hc hm).injective hr
  have hpq : p ∘ e.symm = cycleVertices c b m := by
    funext j
    simpa using (he (e.symm j)).symm
  have hmap : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := by simp
  have hs : (∑ i, (w ∘ e.symm) i) = 1 := by
    simpa using (e.symm.sum_comp w).trans hsum
  have hwpoint : weightedPoint (cycleVertices c b m) Finset.univ (w ∘ e.symm) = point c b m := by
    have h := weightedPoint_reindex e p Finset.univ w
    rwa [hpq, hmap, hpoint] at h
  have hw : w ∘ e.symm = cycleWarm c b m := by
    funext i
    exact (cycle_affineIndependent hc hm).eq_of_sum_eq_sum
      (hs.trans (cycleWarm_sum c hm).symm)
      (hwpoint.trans (cycleWarm_combination hc hm).symm) i (Finset.mem_univ _)
  have hr' := hrun.reindex e
  rw [hpq, hmap, hw] at hr'
  refine ⟨B.map e.toEmbedding, u ∘ e.symm, hr', ?_, ?_⟩
  · have hset := maintainedSet_reindex e p B
    rwa [hpq, hC] at hset
  · have hpt := weightedPoint_reindex e p B u
    rwa [hpq, hy] at hpt

/-- Any implementation of the actual major-cycle relation, with arbitrary
vertex labels and either allowed deletion convention, is forced to the
explicit next counter state. -/
theorem star_major_forced {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {C' : Set (Space (Fin (b + 1)))} {y' : Space (Fin (b + 1))} {n : ℕ}
    (run : WolfeMajorCycle (oracle c b) (corral c b m) (point c b m) C' y' n) :
    C' = corral c b (m + 1) ∧ y' = point c b (m + 1) ∧ 1 ≤ n ∧ n ≤ 2 := by
  obtain ⟨B, u, hrun, hC, hy⟩ := star_major_reindexed hc hm run
  obtain ⟨hn1, hn2, hC', hy'⟩ := (star_minor_cycle hc hm).2 B u n hrun
  exact ⟨hC.symm.trans hC', hy.symm.trans hy', hn1, hn2⟩

theorem corral_initial (c : ℝ) (b : ℕ) :
    corral c b 0 = {embedding (vertex (widths c b) ∅)} := by
  rw [corral, Counter.corralSet_initial, Set.image_singleton]

/-- Induction on the actual major-cycle relation, not an assumed counter
trajectory. It applies to any completed run of any proposed duration. -/
theorem wolfeRun_prefix {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (run : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N) :
    ∀ m, m ≤ N → m ≤ 2 ^ b → run.point m = point c b m ∧ run.corral m = corral c b m := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨run.initial.trans (point_initial c b).symm,
      run.initial_corral.trans (corral_initial c b).symm⟩
  | succ m ih =>
    intro hmN hmM
    obtain ⟨hy, hC⟩ := ih (by omega) (by omega)
    have hstep := run.step m (by omega)
    rw [hy, hC] at hstep
    have h := star_major_forced hc (by omega) hstep
    exact ⟨h.2.1, h.1⟩

/-- Every completed Wolfe run on the explicit star has exactly `2^b` major
cycles. Shorter runs contradict strict improvement; longer runs would need
a strictly improving step at the already terminal origin. -/
theorem wolfeRun_length {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (run : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N) : N = 2 ^ b := by
  have hp := wolfeRun_prefix hc run
  by_cases hlt : N < 2 ^ b
  · have hstop := run.terminal
    rw [(hp N le_rfl hlt.le).1] at hstop
    exact ((point_improving hc hlt).not_ge hstop).elim
  · have hMN : 2 ^ b ≤ N := by omega
    by_contra hne
    have hstep := (run.step (2 ^ b) (by omega)).1
    rw [(hp (2 ^ b) hMN le_rfl).1, point_terminal] at hstep
    simp at hstep

/-- A completed legal Wolfe run exists; the count theorem is not vacuous. -/
def explicitWolfeRun {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b) where
  point := point c b
  corral := corral c b
  minorCount := fun m => if hm : m < 2 ^ b then (star_major_exists hc hm).choose else 0
  initial := point_initial c b
  initial_corral := corral_initial c b
  step := by
    intro m hm
    simpa only [dif_pos hm] using (star_major_exists hc hm).choose_spec.2.2
  terminal := by simp

/-- The star lower bound for the actual Wolfe method, universally over all
vertex listings, all affine projection choices, and both zero-deletion
conventions. The detailed corral-size/deletion schedule is supplied separately. -/
theorem wolfe_star_exact {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    Nonempty (WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b)) ∧
    (∀ N (run : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = point c b m ∧ run.corral m = corral c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧ run.point N = 0) := by
  refine ⟨⟨explicitWolfeRun hc b⟩, ?_⟩
  intro N run
  have hN := wolfeRun_length hc run
  have hp : ∀ m ≤ N, run.point m = point c b m ∧ run.corral m = corral c b m := by
    intro m hm
    exact wolfeRun_prefix hc run m hm (by omega)
  refine ⟨hN, hp, ?_, ?_⟩
  · intro m hm
    have hstep := run.step m hm
    rw [(hp m hm.le).1, (hp m hm.le).2] at hstep
    exact (star_major_forced hc (by omega) hstep).2.2
  · rw [(hp N le_rfl).1, hN, point_terminal]

/-- Permanent memory reproduces the completed iterates of the actual Wolfe
run on the star, not merely an independently supplied certified trajectory. -/
theorem permanentMemory_matches_wolfe {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (wolfe : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N)
    (memory : ExactRetentionRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b))
    (hfull : ∀ m ≤ 2 ^ b, memory.retained m = memory.history m) :
    N = 2 ^ b ∧ ∀ m ≤ 2 ^ b, memory.point m = wolfe.point m := by
  have hN := wolfeRun_length hc wolfe
  refine ⟨hN, ?_⟩
  intro m hm
  have hw := wolfeRun_prefix hc wolfe m (by omega) hm
  have hf := (permanentMemory_agreement hc memory hfull).1 m hm
  exact hf.1.trans hw.1.symm

/-- The retention sandwich is now stated against the corrals of the actual
Wolfe execution. No agreement with the explicit counter is assumed. -/
theorem retention_matches_wolfe {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (wolfe : WolfeRun (oracle c b) (embedding (vertex (widths c b) ∅)) N)
    (retained : ExactRetentionRun (oracle c b) (embedding (vertex (widths c b) ∅)) (2 ^ b))
    (hcorral : ∀ m ≤ 2 ^ b, wolfe.corral m ⊆ retained.retained m) :
    N = 2 ^ b ∧ (∀ m ≤ 2 ^ b, retained.point m = wolfe.point m) ∧
    (∀ m < 2 ^ b, inner ℝ (oracle c b (retained.point m)) (retained.point m) < ‖retained.point m‖ ^ 2) ∧
    ‖retained.point (2 ^ b)‖ ^ 2 ≤
      inner ℝ (oracle c b (retained.point (2 ^ b))) (retained.point (2 ^ b)) := by
  have hN := wolfeRun_length hc wolfe
  have hw : ∀ m ≤ 2 ^ b, wolfe.point m = point c b m ∧ wolfe.corral m = corral c b m := by
    intro m hm
    exact wolfeRun_prefix hc wolfe m (by omega) hm
  have hc' : ∀ m ≤ 2 ^ b, corral c b m ⊆ retained.retained m := by
    intro m hm
    rw [← (hw m hm).2]
    exact hcorral m hm
  have hr := retention_agreement hc retained hc'
  exact ⟨hN, fun m hm => (hr.1 m hm).1.trans (hw m hm).1.symm, hr.2.2⟩

end
end SPLP.Star
