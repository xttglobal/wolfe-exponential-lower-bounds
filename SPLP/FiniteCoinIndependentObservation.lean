/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinFibres

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem observation_bool_event (b : ℝ) {β : Type} (obs : (ι → Bool) → β)
    (B : (ι → Bool) → Bool) (g : β → Bool → ℝ) (v : β) (c : Bool) :
    eventExpectation b (fun w => obs w = v ∧ B w = c) (fun w => g (obs w) (B w)) =
      mass b (fun w => obs w = v ∧ B w = c) * g v c := by
  calc
    _ = eventExpectation b (fun w => obs w = v ∧ B w = c) (fun _ => g v c) :=
      eventExpectation_congr_on b _ _ _ (fun w hw => by rw [hw.1, hw.2])
    _ = _ := eventExpectation_const b (g v c) _

/-- Fibrewise Bernoulli independence suffices to integrate every payoff
of the observation and bit, without a conditional-probability library. -/
theorem independent_observation_expectation (b : ℝ) {β : Type} (obs : (ι → Bool) → β)
    (B : (ι → Bool) → Bool)
    (hind : ∀ v, mass b (fun w => obs w = v ∧ B w = true) = b * mass b (fun w => obs w = v))
    (g : β → Bool → ℝ) :
    expectation b (fun w => g (obs w) (B w)) =
      expectation b (fun w => (1 - b) * g (obs w) false + b * g (obs w) true) := by
  rw [← sum_eventExpectation b obs (fun w => g (obs w) (B w)),
    expectation_observation b obs (fun v => (1 - b) * g v false + b * g v true)]
  apply Finset.sum_congr rfl
  intro v _
  have ht := hind v
  have hs := mass_bool_split b (fun w => obs w = v) B
  have hf : mass b (fun w => obs w = v ∧ B w = false) = (1 - b) * mass b (fun w => obs w = v) := by
    linarith
  rw [eventExpectation_bool_split b _ B, observation_bool_event, observation_bool_event, hf, ht]
  ring

end
end SPLP.FiniteCoins
