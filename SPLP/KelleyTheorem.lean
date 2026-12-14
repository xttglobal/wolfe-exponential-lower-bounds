/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.KelleyComponents

namespace SPLP.Kelley
noncomputable section
open Counter

theorem trial_initial (c : ℝ) (b : ℕ) : trial c b 0 = -start b := by
  rw [trial, closedPoint_initial, counter_start]

theorem history_card {c : ℝ} (hc : 3 ≤ c) {b : ℕ} :
    ∀ m ≤ 2 ^ b, (history (widths c b) m).ncard = m + 1 := by
  intro m
  induction m with
  | zero => intro _; rw [history_zero]; simp
  | succ m ih =>
    intro hm
    have hnew := new_plane hc (b := b) (m := m) (by omega)
    rw [slope_counter, trial, neg_neg, closedPoint_oracle hc (by omega)] at hnew
    rw [history_succ, Set.ncard_insert_of_notMem hnew (history_finite c b m), ih (by omega)]

theorem best_queried_bound {c : ℝ} (hc : 3 ≤ c) {b N : ℕ} (run : Run c b N) :
    ∀ z ∈ insert (start b) (run.point '' Set.Iio N), 2 / 9 < objective c b z := by
  intro z hz
  rcases hz with rfl | ⟨m, hm, rfl⟩
  · rw [objective_start (by linarith : 0 ≤ c)]
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  · exact ((run_exact hc run).2.2.1 m hm).1

theorem first_accuracy {c : ℝ} (hc : 3 ≤ c) {b N : ℕ} (run : Run c b N) :
    ∀ m ≤ N, (objective c b (run.point m) ≤ 2 / 9 ↔ m = N) := by
  intro m hm
  constructor
  · intro h
    by_contra hne
    exact ((run_exact hc run).2.2.1 m (by omega)).1.not_ge h
  · rintro rfl
    rw [(run_exact hc run).2.1, objective_zero]
    norm_num

/-- All clauses of `thm:kelley`, with k=b+1 and no run/duality premise.
The component assertion is proved for its literal observed-slope models.
Every master is solved globally and uniquely. -/
theorem exponential_separation {c : ℕ} (hc : 3 ≤ c) (b : ℕ) :
    StrongConvexOn Set.univ 1 (objective (c : ℝ) b) ∧
    objective (c : ℝ) b 0 = 0 ∧
    (∀ z, objective (c : ℝ) b 0 ≤ objective (c : ℝ) b z) ∧
    (∀ z, objective (c : ℝ) b z ≤ objective (c : ℝ) b 0 → z = 0) ∧
    (∑ j : Fin (b + 1), Encoding.unsignedBits (c ^ (j.val + 1))) ≤
      (c.log2 + 1) * (b + 1) ^ 2 + (b + 1) ∧
    ((∑ j : Fin (b + 1), Encoding.unsignedBits (c ^ (j.val + 1))) : ℝ) ≤
      3 * (b + 1 : ℕ) ^ 2 * Real.logb 2 c ∧
    slope (c : ℝ) b (start b) = start b ∧
    (∀ z x, nonsmooth (c : ℝ) b z + inner ℝ (slope (c : ℝ) b z) (x - z) ≤ nonsmooth (c : ℝ) b x) ∧
    Nonempty (Run (c : ℝ) b (2 ^ b)) ∧
    (∀ N (run : Run (c : ℝ) b N),
      N = 2 ^ b ∧ run.point N = 0 ∧ (run.planes N).ncard = N + 1 ∧
      (∀ m < N, 2 / 9 < objective (c : ℝ) b (run.point m) ∧
        2 / 9 < gap (c : ℝ) b (run.planes m) (run.point m) ∧
        slope (c : ℝ) b (run.point m) ∉ run.planes m) ∧
      (∀ z ∈ insert (start b) (run.point '' Set.Iio N), 2 / 9 < objective (c : ℝ) b z) ∧
      (∀ m ≤ N, objective (c : ℝ) b (run.point m) ≤ 2 / 9 ↔ m = N)) ∧
    (∀ N (run : Prefix (c : ℝ) b N), ∀ m, m ≤ N → m ≤ 2 ^ b →
      run.point m = trial (c : ℝ) b m ∧ run.planes m = history (widths (c : ℝ) b) m) ∧
    (∀ z, componentMaster (firstSlopes b) (-start b) ≤ componentMaster (firstSlopes b) z) ∧
    (∀ z, componentMaster (firstSlopes b) z ≤ componentMaster (firstSlopes b) (-start b) → z = -start b) ∧
    (∀ z, componentModel (secondSlopes (c : ℝ) b) z = nonsmooth (c : ℝ) b z) ∧
    (∀ z, componentMaster (secondSlopes (c : ℝ) b) 0 ≤ componentMaster (secondSlopes (c : ℝ) b) z) ∧
    (∀ z, componentMaster (secondSlopes (c : ℝ) b) z ≤ componentMaster (secondSlopes (c : ℝ) b) 0 → z = 0) ∧
    (∑ j : Fin (b + 1), (secondSlopes (c : ℝ) b j).ncard) = 2 * (b + 1) := by
  have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := by positivity
  refine ⟨objective_strongConvex _ b, objective_zero _ b, (objective_minimum hc0 b).1,
    (objective_minimum hc0 b).2, Encoding.powers_total_bits c (b + 1),
    Encoding.powers_total_bits_real (by omega) (by omega), slope_start _ b,
    slope_subgradient hc0 b, ⟨referenceRun hcR b⟩, ?_,
    fun _ run => prefix_agreement hcR run, component_separation hc0 b⟩
  intro N run
  obtain ⟨hN, hz, hgap, ha⟩ := run_exact hcR run
  refine ⟨hN, hz, ?_, hgap, best_queried_bound hcR run, first_accuracy hcR run⟩
  rw [(ha N le_rfl).2]
  exact history_card hcR N (by omega)

end
end SPLP.Kelley
