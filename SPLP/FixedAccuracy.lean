/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAccuracy
import SPLP.GraphRetention

/-! The fixed additive accuracy corollary, for actual completed runs. -/
namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E]

/-- The target is first reached at the terminal completed iterate. -/
def FixedAccuracyTrajectory (point : ℕ → E) (T : ℕ) : Prop :=
  (∀ m < T, 2 / 9 < ‖point m‖) ∧ point T = 0 ∧
    ∀ m ≤ T, (1 / 2 * ‖point m‖ ^ 2 ≤ 2 / 81 ↔ m = T)

theorem fixedAccuracyTrajectory_of_gap {point : ℕ → E} {T : ℕ}
    (hgap : ∀ m < T, 2 / 9 < ‖point m‖) (hz : point T = 0) :
    FixedAccuracyTrajectory point T := by
  refine ⟨hgap, hz, ?_⟩
  intro m hm
  constructor
  · intro hacc
    by_contra hne
    have h := hgap m (by omega)
    nlinarith [norm_nonneg (point m)]
  · rintro rfl
    norm_num [hz]

theorem FixedAccuracyTrajectory.congr {point other : ℕ → E} {T : ℕ}
    (h : FixedAccuracyTrajectory point T) (heq : ∀ m ≤ T, other m = point m) :
    FixedAccuracyTrajectory other T := by
  apply fixedAccuracyTrajectory_of_gap
  · intro m hm
    rw [heq m hm.le]
    exact h.1 m hm
  · rw [heq T le_rfl]
    exact h.2.1

variable [InnerProductSpace ℝ E]

/-- Both methods exist, and their durations are derived from their stopping
tests. The same exponential count is the first fixed-accuracy hitting time. -/
def FixedAccuracyRuns (oracle : E → E) (start : E) (T : ℕ) : Prop :=
  Nonempty (WolfeRun oracle start T) ∧
  (∃ run : CompletedRetentionRun oracle start T, ∀ m ≤ T, run.retained m = run.history m) ∧
  (∀ N (run : WolfeRun oracle start N), N = T ∧ FixedAccuracyTrajectory run.point N) ∧
  (∀ N (run : CompletedRetentionRun oracle start N),
    (∀ m ≤ N, run.retained m = run.history m) →
    N = T ∧ FixedAccuracyTrajectory run.point N)

theorem fixedAccuracyRuns_of_agreement {oracle : E → E} {start : E} {T : ℕ}
    (hex : Nonempty (WolfeRun oracle start T))
    (hw : ∀ N (run : WolfeRun oracle start N), N = T ∧ FixedAccuracyTrajectory run.point N)
    (hfull : FullCorrectionAgreement oracle start T) :
    FixedAccuracyRuns oracle start T := by
  refine ⟨hex, hfull.1, hw, ?_⟩
  intro N run hret
  obtain ⟨wolfe⟩ := hex
  obtain ⟨_, hN, heq⟩ := hfull.2 T wolfe N run hret
  refine ⟨hN, ?_⟩
  subst N
  exact (hw T wolfe).2.congr (fun m hm => (heq m hm).1)

namespace Matching
open Counter

theorem pointMap_norm_accuracy {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    2 / 9 < ‖pointMap b (closedPoint c b m)‖ := by
  have h := closedPoint_first_accuracy hc hm
  have hn := PiLp.norm_apply_le (pointMap b (closedPoint c b m)) (Sum.inl (0 : Fin (b + 1)))
  simp only [pointMap, Block.embedding_inl, Pi.zero_apply, zero_div, add_zero,
    Real.norm_eq_abs] at hn
  exact h.trans_le ((le_abs_self _).trans hn)

/-- Matching part of `cor:fixedaccuracy`, with every permitted tie order. -/
theorem fixedAccuracy {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    FixedAccuracyRuns (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b) := by
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact hc b tie hinj htie
  refine fixedAccuracyRuns_of_agreement hex ?_ (fullCorrection hc b tie hinj htie)
  intro N run
  obtain ⟨hN, hp, _, hz⟩ := hall N run
  refine ⟨hN, fixedAccuracyTrajectory_of_gap ?_ hz⟩
  intro m hm
  rw [(hp m hm.le).1]
  exact pointMap_norm_accuracy hc (by omega)

end Matching

namespace Star
open Counter

theorem point_norm_accuracy {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    2 / 9 < ‖point c b m‖ := by
  have hbox := closedPoint_norm_accuracy hc hm
  obtain ⟨hs, hη⟩ := counter_projection_data hc hm.le
  have heq : ‖point c b m‖ ^ 2 = factor (closedPoint c b m) * ‖closedPoint c b m‖ ^ 2 :=
    transformed_norm_sq hs hη
  have hfactor := mul_le_mul_of_nonneg_right (factor_ge_one hη) (sq_nonneg ‖closedPoint c b m‖)
  nlinarith [norm_nonneg (point c b m), norm_nonneg (closedPoint c b m)]

/-- Star part of `cor:fixedaccuracy`, including every permitted starting
order and tie order, in the original integer-valued normalization. -/
theorem fixedAccuracy {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie rank : Option (Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (some j) < tie none)
    (hrank : Function.Injective rank) (hfirst : ∀ j, rank none < rank (some j)) :
    FixedAccuracyRuns (orderOracle c b tie) (greedyVertex (setFunction c b) rank) (2 ^ b) := by
  have hfull := fullCorrection hc b tie rank hinj htie hrank hfirst
  rw [greedy_start c b rank hrank hfirst] at hfull ⊢
  obtain ⟨hex, hall⟩ := orderBased_wolfe_exact hc b tie hinj htie
  refine fixedAccuracyRuns_of_agreement hex ?_ hfull
  intro N run
  obtain ⟨hN, hp, _, hz⟩ := hall N run
  refine ⟨hN, fixedAccuracyTrajectory_of_gap ?_ hz⟩
  intro m hm
  rw [(hp m hm.le).1]
  exact point_norm_accuracy hc (by omega)

end Star
end
end SPLP
