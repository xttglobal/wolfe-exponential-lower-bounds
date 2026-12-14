/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshRunLaw

namespace SPLP.FiniteCoins
noncomputable section
open scoped Classical

theorem mass_all_false {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ) :
    mass b (fun w : ι → Bool => ∀ i, w i = false) = (1 - b) ^ Fintype.card ι := by
  have he : (fun w : ι → Bool => ∀ i, w i = false) =
      fun w => w = (fun _ => false) := by
    funext w
    exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [he]
  simp [mass, weight, bitWeight]

theorem expectation_all_false {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ)
    (d : DecidablePred (fun w : ι → Bool => ∀ i, w i = false)) :
    expectation b (fun w : ι → Bool => @ite ℝ (∀ i, w i = false) (d w) 1 0) =
      (1 - b) ^ Fintype.card ι := by
  calc
    _ = mass b (fun w : ι → Bool => ∀ i, w i = false) := by
      unfold expectation mass
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : ∀ i, w i = false <;> simp [h]
    _ = _ := mass_all_false b

theorem expectation_indicator_const {ι : Type} [Fintype ι] [DecidableEq ι]
    (b a : ℝ) (P : (ι → Bool) → Prop) (d : DecidablePred P) :
    expectation b (fun w => @ite ℝ (P w) (d w) a 0) =
      expectation b (fun w => @ite ℝ (P w) (d w) 1 0) * a := by
  unfold expectation
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

end
end SPLP.FiniteCoins

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem natural_empty_support_iff {n : ℕ} {F : Rows (Fin (n + 1))}
    (hF : NaturalGamma F) (w : Fin (n + 1) → Bool) :
    fixedSupport F w = ∅ ↔ ∀ i : Fin n, w i.succ = false := by
  constructor
  · intro he i
    have hi : i.succ ∉ fixedSupport F w := by rw [he]; simp
    have hz : F.gamma i.succ = 0 := by rw [hF]; simp
    simpa [mem_fixedSupport, hz] using hi
  · intro hw
    apply Finset.eq_empty_of_forall_notMem
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz : F.gamma 0 = 1 := by rw [hF]; simp
      simp [mem_fixedSupport, hz]
    · have hz : F.gamma j.succ = 0 := by rw [hF]; simp
      simp [mem_fixedSupport, hz, hw j]

theorem natural_empty_support_expectation {n : ℕ} (b : ℝ)
    {F : Rows (Fin (n + 1))} (hF : NaturalGamma F) :
    FiniteCoins.expectation b (fun w => if fixedSupport F w = ∅ then 1 else 0) =
      (1 - b) ^ n := by
  simp only [natural_empty_support_iff hF]
  rw [FiniteCoins.expectation_consBit]
  have hh : FiniteCoins.expectation b
      (fun w : Fin n → Bool => if ∀ i, w i = false then (1 : ℝ) else 0) = (1 - b) ^ n :=
    by simpa only [Fintype.card_fin] using
      FiniteCoins.expectation_all_false (ι := Fin n) b (fun _ => inferInstance)
  simp only [FiniteCoins.consBit, Fin.cases_succ]
  calc
    _ = FiniteCoins.expectation b
        (fun w : Fin n → Bool => if ∀ i, w i = false then (1 : ℝ) else 0) := by ring
    _ = _ := hh

theorem phaseExpectation_no_pivots {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) :
    phaseExpectation b F (fun out => if out.pivots = [] then 1 else 0) =
      FiniteCoins.expectation b (fun w => if fixedSupport F w = ∅ then 1 else 0) := by
  rw [phaseExpectation_call]
  apply congrArg (FiniteCoins.expectation b)
  funext w
  by_cases he : fixedSupport F w = ∅
  · simp only [runTape, dif_pos he, Result.join, ↓reduceIte, phaseExpectation_const, if_pos he]
  · simp only [runTape, dif_neg he, Result.join, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.cons_ne_nil,
      phaseExpectation_const, if_neg he]

/-- A natural phase has duration one exactly when its first fresh word
contains no counting choice above coordinate zero. Later words integrate out. -/
theorem natural_phase_one_atom {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (hF : NaturalGamma F) :
    FiniteCoins.expectation b (fun w => if duration n F w = 1 then 1 else 0) =
      (1 - b) ^ n := by
  have h := sample_expectation b F (fun out => if out.pivots = [] then (1 : ℝ) else 0)
  simpa only [duration, Nat.add_eq_right, List.length_eq_zero_iff,
    phaseExpectation_no_pivots, natural_empty_support_expectation b hF] using h

end
end SPLP.Window.Fresh
