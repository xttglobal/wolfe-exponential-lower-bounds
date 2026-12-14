/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingCubicTheorem
import SPLP.MatchingWindowTolerance

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

theorem orderOracle_isBaseLinopt {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (tie : Fin k ⊕ Fin k → ℕ) (ht : Function.Injective tie) :
    IsBaseLinopt c k (orderOracle c k tie) := by
  intro y
  refine ⟨?_, (orderOracle_minimizes hc k tie ht y).2⟩
  change greedyVertex (Block.setFunction 1 (fun j : Fin k => c ^ (j.val + 1)) 0)
    (Block.sortedRank y tie) ∈ (basePolytope (Block.setFunction 1 (fun j : Fin k => c ^ (j.val + 1)) 0)).extremePoints ℝ
  rw [Block.greedy_eq_embedding _ _ _ _ (Block.sortedRank_injective y tie ht),
    Block.basePolytope_extremePoints _ _ _ (by intro j; change 0 ≤ 1 + c ^ (j.val + 1); positivity)]
  refine Set.mem_image_of_mem _ ?_
  intro j
  change (if Block.sortedRank y tie (.inr j) < Block.sortedRank y tie (.inl j)
    then (0 : ℝ) / 2 - c ^ (j.val + 1) else 1 - 0 / 2) = _ ∨ _
  split_ifs <;> simp_all

theorem freshOracle_isBaseLinopt {c : ℝ} (hc : 0 ≤ c) (q : ℕ)
    (w : Window.Fresh.AllRunCoinIndex q → Bool) (t : ℕ) :
    IsBaseLinopt c (q + 1) (freshOracle c q w t) :=
  orderOracle_isBaseLinopt hc (q + 1) _ (wordTie_injective _ _)

/-- Every completed iterate before the exact terminal time fails both
accuracy criteria, for every legal run and every realized fresh schedule. -/
theorem fresh_first_accuracy {c : ℝ} (hc : 10 ≤ c) (q : ℕ)
    (w : Window.Fresh.AllRunCoinIndex q → Bool) {N : ℕ}
    (run : WolfeScheduledRun (freshOracle c q w) (start c (q + 1)) N)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hη : 0 ≤ η) (hηc : η ≤ c + 1)
    (t : ℕ) (ht : t ≤ N) :
    ((1 / 2 : ℝ) * ‖run.point t‖ ^ 2 ≤ ε ↔ t = freshDuration q w) ∧
    (linearOracleGap (basePolytope (setFunction c (q + 1))) (run.point t) ≤ η ↔
      t = freshDuration q w) := by
  have ho := fun s => freshOracle_isBaseLinopt (by linarith : 0 ≤ c) q w s
  have htime := fresh_run_duration hc q w run
  have hacc := run_first_accuracy hc (q + 1) ho run hη hηc t ht
  have hz := run_terminal_zero hc (q + 1) ho run
  constructor
  · constructor
    · intro h
      exact ((hacc.2.mp (h.trans hε1)).trans htime)
    · intro h
      have he : t = N := h.trans htime.symm
      simpa only [he, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using hε
  · exact hacc.1.trans (by rw [htime])

/-- A stopping count is supplied by an actual completed run and an iterate
meeting at least one of the two criteria. No choice of minor cycles is fixed. -/
def FreshAccuracyCount (c : ℝ) (q : ℕ) (ε η : ℝ)
    (w : Window.Fresh.AllRunCoinIndex q → Bool) (t : ℕ) : Prop :=
  ∃ N, ∃ run : WolfeScheduledRun (freshOracle c q w) (start c (q + 1)) N,
    t ≤ N ∧ ((1 / 2 : ℝ) * ‖run.point t‖ ^ 2 ≤ ε ∨
      linearOracleGap (basePolytope (setFunction c (q + 1))) (run.point t) ≤ η)

theorem freshAccuracyCount_iff {c : ℝ} (hc : 10 ≤ c) (q : ℕ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hη : 0 ≤ η) (hηc : η ≤ c + 1)
    (w : Window.Fresh.AllRunCoinIndex q → Bool) (t : ℕ) :
    FreshAccuracyCount c q ε η w t ↔ t = freshDuration q w := by
  constructor
  · rintro ⟨N, run, ht, h⟩
    have ha := fresh_first_accuracy hc q w run hε hε1 hη hηc t ht
    exact h.elim ha.1.mp ha.2.mp
  · intro ht
    obtain ⟨run⟩ := fresh_execution hc q w
    refine ⟨freshDuration q w, run, ht.le, Or.inl ?_⟩
    exact (fresh_first_accuracy hc q w run hε hε1 hη hηc t ht.le).1.mpr ht

/-- The accuracy stopping law agrees with the full run law at every real
threshold, rather than merely inheriting one asymptotic lower bound. -/
theorem fresh_accuracy_lower_tail_eq {c : ℝ} (hc : 10 ≤ c) (q : ℕ) (b z : ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hη : 0 ≤ η) (hηc : η ≤ c + 1) :
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      ∃ t : ℕ, FreshAccuracyCount c q ε η w t ∧ (t : ℝ) < z) =
    FiniteCoins.mass b (fun w : Window.Fresh.AllRunCoinIndex q → Bool =>
      (freshDuration q w : ℝ) < z) := by
  apply FiniteCoins.mass_congr
  intro w
  simp only [freshAccuracyCount_iff hc q hε hε1 hη hηc]
  simp

theorem fresh_accuracy_mean {c : ℝ} (hc : 10 ≤ c) (q : ℕ)
    {b ε η : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hη : 0 ≤ η) (hηc : η ≤ c + 1)
    (T : (Window.Fresh.AllRunCoinIndex q → Bool) → ℕ)
    (hT : ∀ w, FreshAccuracyCount c q ε η w (T w)) :
    (q + 1 : ℕ) + b * (q.choose 2 : ℝ) + b ^ 3 * (q.choose 3 : ℝ) ≤
      FiniteCoins.expectation b (fun w => (T w : ℝ)) := by
  have he : T = freshDuration q := funext (fun w =>
    (freshAccuracyCount_iff hc q hε hε1 hη hηc w (T w)).mp (hT w))
  rw [he]
  exact fresh_mean_lower hb hb1 q

end
end SPLP.MatchingWindow
