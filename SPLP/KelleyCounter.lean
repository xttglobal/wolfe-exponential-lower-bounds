/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.KelleyObjective
import SPLP.CounterTrajectory

namespace SPLP.Kelley
noncomputable section
open Counter

def trial (c : ℝ) (b m : ℕ) : Space b := -closedPoint c b m
def gap (c : ℝ) (b : ℕ) (H : Set (Space b)) (z : Space b) : ℝ :=
  nonsmooth c b z - model H z

theorem history_finite (c : ℝ) (b m : ℕ) : (history (widths c b) m).Finite := by
  induction m with
  | zero => rw [history_zero]; exact Set.finite_singleton _
  | succ m ih => rw [history_succ]; exact ih.insert _

theorem history_nonempty (c : ℝ) (b m : ℕ) : (history (widths c b) m).Nonempty :=
  ⟨vertex (widths c b) ∅, Or.inl rfl⟩

theorem trial_master {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m ≤ 2 ^ b) :
    model (history (widths c b) m) (trial c b m) = -‖closedPoint c b m‖ ^ 2 ∧
    master (history (widths c b) m) (trial c b m) = -‖closedPoint c b m‖ ^ 2 / 2 ∧
    (∀ z, master (history (widths c b) m) (trial c b m) ≤ master (history (widths c b) m) z) ∧
    (∀ z, master (history (widths c b) m) z ≤ master (history (widths c b) m) (trial c b m) →
      z = trial c b m) :=
  master_duality (history_finite c b m) (history_nonempty c b m)
    (closedPoint_fullCorrection hc hm).1 (closedPoint_history_optimal_le hc hm)

theorem trial_errors {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    2 / 9 < objective c b (trial c b m) ∧
    2 / 9 < gap c b (history (widths c b) m) (trial c b m) := by
  have hcoord := coordinate_abs_le (by linarith : 1 ≤ c) b (trial c b m) 0
  have hfirst := closedPoint_first_accuracy hc hm
  have hns : 2 / 9 < nonsmooth c b (trial c b m) := by
    change |-(closedPoint c b m 0)| ≤ _ at hcoord
    rw [abs_neg] at hcoord
    exact hfirst.trans_le ((le_abs_self _).trans hcoord)
  have hmodel := (trial_master hc hm.le).1
  constructor
  · unfold objective
    nlinarith [sq_nonneg ‖trial c b m‖]
  · unfold gap
    rw [hmodel]
    nlinarith [sq_nonneg ‖closedPoint c b m‖]

@[simp] theorem trial_terminal (c : ℝ) (b : ℕ) : trial c b (2 ^ b) = 0 := by
  simp [trial]

theorem terminal_gap {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    gap c b (history (widths c b) (2 ^ b)) (trial c b (2 ^ b)) = 0 := by
  unfold gap
  rw [(trial_master hc (le_refl (2 ^ b))).1]
  simp [nonsmooth]

/-- The literal exact Kelley updates, with no assumed dual iterate or
prescribed history. The length is arbitrary, so prefixes are covered. -/
structure Prefix (c : ℝ) (b N : ℕ) where
  point : ℕ → Space b
  planes : ℕ → Set (Space b)
  initial_planes : planes 0 = {start b}
  master_minimum : ∀ m ≤ N, ∀ z, master (planes m) (point m) ≤ master (planes m) z
  update : ∀ m < N, planes (m + 1) = insert (slope c b (point m)) (planes m)

/-- The stopping rule is the displayed model gap tolerance 2/9. -/
structure Run (c : ℝ) (b N : ℕ) extends Prefix c b N where
  improving : ∀ m < N, 2 / 9 < gap c b (planes m) (point m)
  terminal : gap c b (planes N) (point N) ≤ 2 / 9

def referenceRun {c : ℝ} (hc : 3 ≤ c) (b : ℕ) : Run c b (2 ^ b) where
  point := trial c b
  planes := history (widths c b)
  initial_planes := by rw [history_zero, counter_start]
  master_minimum := fun _ hm => (trial_master hc hm).2.2.1
  update := by
    intro m hm
    rw [slope_counter, trial, neg_neg, closedPoint_oracle hc hm, history_succ]
  improving := fun _ hm => (trial_errors hc hm).2
  terminal := by rw [terminal_gap hc]; norm_num

theorem prefix_agreement {c : ℝ} (hc : 3 ≤ c) {b N : ℕ} (run : Prefix c b N) :
    ∀ m, m ≤ N → m ≤ 2 ^ b →
      run.point m = trial c b m ∧ run.planes m = history (widths c b) m := by
  intro m
  induction m with
  | zero =>
    intro hmN hm
    have hH : run.planes 0 = history (widths c b) 0 := by rw [run.initial_planes, history_zero, counter_start]
    refine ⟨?_, hH⟩
    apply (trial_master hc hm).2.2.2
    rw [← hH]
    exact run.master_minimum 0 hmN _
  | succ m ih =>
    intro hmN hm
    obtain ⟨hp, hH⟩ := ih (by omega) (by omega)
    have hnext : run.planes (m + 1) = history (widths c b) (m + 1) := by
      rw [run.update m (by omega), hp, hH, slope_counter, trial, neg_neg,
        closedPoint_oracle hc (by omega), history_succ]
    refine ⟨?_, hnext⟩
    apply (trial_master hc hm).2.2.2
    rw [← hnext]
    exact run.master_minimum _ hmN _

theorem run_duration {c : ℝ} (hc : 3 ≤ c) {b N : ℕ} (run : Run c b N) : N = 2 ^ b := by
  by_cases hN : N < 2 ^ b
  · obtain ⟨hp, hH⟩ := prefix_agreement hc run.toPrefix N le_rfl hN.le
    have h := run.terminal
    rw [hp, hH] at h
    exact ((trial_errors hc hN).2.not_ge h).elim
  · by_contra hne
    have hMN : 2 ^ b < N := by omega
    obtain ⟨hp, hH⟩ := prefix_agreement hc run.toPrefix (2 ^ b) hMN.le le_rfl
    have h := run.improving (2 ^ b) hMN
    rw [hp, hH, terminal_gap hc] at h
    norm_num at h

theorem new_plane {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    slope c b (trial c b m) ∉ history (widths c b) m := by
  rw [slope_counter, trial, neg_neg]
  exact improving_vertex_new (closedPoint_history_optimal_le hc hm.le) (closedPoint_improving hc hm)

theorem run_exact {c : ℝ} (hc : 3 ≤ c) {b N : ℕ} (run : Run c b N) :
    N = 2 ^ b ∧ run.point N = 0 ∧
    (∀ m < N, 2 / 9 < objective c b (run.point m) ∧
      2 / 9 < gap c b (run.planes m) (run.point m) ∧
      slope c b (run.point m) ∉ run.planes m) ∧
    (∀ m ≤ N, run.point m = trial c b m ∧ run.planes m = history (widths c b) m) := by
  have hN := run_duration hc run
  have ha := prefix_agreement hc run.toPrefix
  refine ⟨hN, ?_, ?_, fun m hm => ha m hm (by omega)⟩
  · rw [(ha N le_rfl (by omega)).1, hN, trial_terminal]
  · intro m hm
    rw [(ha m hm.le (by omega)).1, (ha m hm.le (by omega)).2]
    have hlt : m < 2 ^ b := by omega
    exact ⟨(trial_errors hc hlt).1, (trial_errors hc hlt).2, new_plane hc hlt⟩

end
end SPLP.Kelley
