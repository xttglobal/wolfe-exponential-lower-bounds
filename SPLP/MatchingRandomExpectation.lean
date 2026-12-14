/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingOrientationMoments

namespace SPLP.MatchingRandom
noncomputable section
open scoped Classical
open FiniteUniform

/-- Exact common major-cycle count for the sampled fixed order. -/
def duration {k : ℕ} (σ : Orders k) : ℕ :=
  Window.remainingCalls (MatchingWindow.orderWord (rank σ)) k 0 Window.Rows.empty

theorem duration_is_actual {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (σ : Orders k) :
    Nonempty (WolfeRun (MatchingWindow.orderOracle c k (rank σ)) (MatchingWindow.start c k) (duration σ)) ∧
    (∀ N (run : WolfeRun (MatchingWindow.orderOracle c k (rank σ)) (MatchingWindow.start c k) N), N = duration σ) := by
  refine ⟨MatchingWindow.order_run_exists hc k (rank σ) (rank_injective σ), ?_⟩
  intro N run
  exact Window.fixedTieOracle_run_duration hc k _
    (MatchingWindow.orderPullbackRun (by linarith) k (rank σ) (rank_injective σ) run)

theorem duration_pointwise (k : ℕ) (σ : Orders (k + 1)) :
    1 + ∑ j : Fin k, 2 ^ Window.phaseCounting (MatchingWindow.orderWord (rank σ)) (k - j.val) j.val ≤ duration σ := by
  obtain ⟨run⟩ := (duration_is_actual (c := 10) (by norm_num) (k + 1) σ).1
  exact (MatchingWindow.order_run_pointwise (c := 10) (by norm_num) k (rank σ) (rank_injective σ) run).2

theorem phase_power_mean (k : ℕ) (j : Fin k) :
    mean (fun σ : Orders (k + 1) =>
      (2 : ℝ) ^ Window.phaseCounting (MatchingWindow.orderWord (rank σ)) (k - j.val) j.val) =
      (3 / 2 : ℝ) ^ j.val := by
  let e : Fin j.val → Fin (k + 1) := fun i => ⟨k - j.val + i.val + 1, by have := i.isLt; have := j.isLt; omega⟩
  have he : Function.Injective e := by
    intro i l hil
    have hh := congrArg Fin.val hil
    apply Fin.ext
    dsimp [e] at hh
    omega
  have hcount (σ : Orders (k + 1)) :
      Window.phaseCounting (MatchingWindow.orderWord (rank σ)) (k - j.val) j.val =
        ∑ i : Fin j.val, if orientation σ (e i) = true then 1 else 0 := by
    unfold Window.phaseCounting Window.countingHigher
    apply Finset.sum_congr rfl
    intro i _
    have hh := orientation_orderWord σ (e i)
    have hv : (e i).val = k - j.val + i.succ.val := by simp [e, Nat.add_assoc]
    rw [hv] at hh
    dsimp only
    simp only [hh]
  simp_rw [hcount]
  have hh := orientation_selected_moment e he 2
  norm_num only at hh
  exact hh

theorem geometric_expectation_sum (k : ℕ) :
    1 + (∑ j : Fin k, (3 / 2 : ℝ) ^ j.val) = 2 * (3 / 2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith only [ih]

/-- The printed expectation bound, on the uniform space of all total
orders and the actual common duration, from an order-independent start. -/
theorem random_fixed_expectation (k : ℕ) :
    2 * (3 / 2 : ℝ) ^ k - 1 ≤ mean (fun σ : Orders (k + 1) => (duration σ : ℝ)) := by
  have hp (σ : Orders (k + 1)) :
      (1 : ℝ) + ∑ j : Fin k,
        (2 : ℝ) ^ Window.phaseCounting (MatchingWindow.orderWord (rank σ)) (k - j.val) j.val ≤ (duration σ : ℝ) := by
    exact_mod_cast duration_pointwise k σ
  have hh := mean_mono hp
  rw [mean_add, mean_const, mean_sum] at hh
  simp_rw [phase_power_mean] at hh
  rwa [geometric_expectation_sum] at hh

end
end SPLP.MatchingRandom
