/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteCoinMonotone

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def eventExpectation (b : ℝ) (E : (ι → Bool) → Prop) (f : (ι → Bool) → ℝ) : ℝ :=
  expectation b (fun w => if E w then f w else 0)

theorem eventExpectation_congr_on (b : ℝ) (E : (ι → Bool) → Prop)
    (f g : (ι → Bool) → ℝ) (h : ∀ w, E w → f w = g w) :
    eventExpectation b E f = eventExpectation b E g := by
  apply congrArg (expectation b)
  funext w
  by_cases he : E w <;> simp [he, h w]

theorem eventExpectation_const (b c : ℝ) (E : (ι → Bool) → Prop) :
    eventExpectation b E (fun _ => c) = mass b E * c := by
  unfold eventExpectation expectation mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : E w <;> simp [he]

theorem eventExpectation_bool_split (b : ℝ) (E : (ι → Bool) → Prop)
    (B : (ι → Bool) → Bool) (f : (ι → Bool) → ℝ) :
    eventExpectation b E f = eventExpectation b (fun w => E w ∧ B w = false) f +
      eventExpectation b (fun w => E w ∧ B w = true) f := by
  unfold eventExpectation expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : E w <;> cases hB : B w <;> simp [he, hB]

/-- Partition a finite sample by an observation of any type. Only its
finite realized image is enumerated; no Fintype structure on histories. -/
theorem sum_eventExpectation (b : ℝ) {β : Type} (obs : (ι → Bool) → β)
    (f : (ι → Bool) → ℝ) :
    (∑ v ∈ Finset.univ.image obs, eventExpectation b (fun w => obs w = v) f) = expectation b f := by
  unfold eventExpectation expectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  have hm : obs w ∈ Finset.univ.image obs := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  simp [hm]

theorem expectation_observation (b : ℝ) {β : Type} (obs : (ι → Bool) → β) (g : β → ℝ) :
    expectation b (fun w => g (obs w)) =
      ∑ v ∈ Finset.univ.image obs, mass b (fun w => obs w = v) * g v := by
  rw [← sum_eventExpectation b obs]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = eventExpectation b (fun w => obs w = v) (fun _ => g v) :=
      eventExpectation_congr_on b _ _ _ (fun w hw => by rw [hw])
    _ = _ := eventExpectation_const b (g v) _

theorem expectation_ge_of_fibre_bounds (b : ℝ) {β : Type}
    (obs : (ι → Bool) → β) (g : β → ℝ) (f : (ι → Bool) → ℝ)
    (h : ∀ v, mass b (fun w => obs w = v) * g v ≤ eventExpectation b (fun w => obs w = v) f) :
    expectation b (fun w => g (obs w)) ≤ expectation b f := by
  rw [expectation_observation b obs g, ← sum_eventExpectation b obs f]
  exact Finset.sum_le_sum (fun v _ => h v)

end
end SPLP.FiniteCoins
