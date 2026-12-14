/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingRandomExpectation
import SPLP.FiniteBinomialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SPLP.MatchingRandom
noncomputable section
open scoped Classical
open FiniteUniform

/-- The counted suffix in the longest natural phase of the (m+2)-pair input. -/
def lastCount (m : ℕ) (σ : Orders (m + 2)) : ℕ :=
  Window.phaseCounting (MatchingWindow.orderWord (rank σ)) 1 m

theorem lastCount_moment (m : ℕ) (a : ℝ) :
    mean (fun σ : Orders (m + 2) => a ^ lastCount m σ) = ((1 + a) / 2) ^ m := by
  let e : Fin m → Fin (m + 2) := fun i => ⟨i.val + 2, by omega⟩
  have he : Function.Injective e := by
    intro i j hij
    have hh := congrArg Fin.val hij
    apply Fin.ext
    dsimp [e] at hh
    omega
  have hcount (σ : Orders (m + 2)) :
      lastCount m σ = ∑ i : Fin m, if orientation σ (e i) = true then 1 else 0 := by
    unfold lastCount Window.phaseCounting Window.countingHigher
    apply Finset.sum_congr rfl
    intro i _
    have hh := orientation_orderWord σ (e i)
    have hv : (e i).val = 1 + i.succ.val := by simp [e]; omega
    rw [hv] at hh
    dsimp only
    simp only [hh]
  simp_rw [hcount]
  exact orientation_selected_moment e he a

theorem lastCount_duration (m : ℕ) (σ : Orders (m + 2)) :
    2 ^ lastCount m σ ≤ duration σ := by
  have hh := duration_pointwise (m + 1) σ
  have hs := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (m + 1)))) =>
    Nat.zero_le (2 ^ Window.phaseCounting (MatchingWindow.orderWord (rank σ)) (m + 1 - j.val) j.val))
    (Finset.mem_univ (Fin.last m))
  simp only [Fin.val_last, Nat.add_sub_cancel_left] at hs
  unfold lastCount
  omega

/-- The printed high-probability lower bound, with K=m+2 pairs.
It also holds at m=0 and for all positive epsilon. -/
theorem random_fixed_tail (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 - Real.exp (-2 * ε ^ 2 * m) ≤
      probability (fun σ : Orders (m + 2) =>
        (2 : ℝ) ^ ((1 / 2 - ε) * m) ≤ (duration σ : ℝ)) := by
  have hb := binomial_lower_tail (lastCount m) m (lastCount_moment m) hε
  have hm : probability (fun σ : Orders (m + 2) => ¬((lastCount m σ : ℝ) < (1 / 2 - ε) * m)) ≤
      probability (fun σ : Orders (m + 2) => (2 : ℝ) ^ ((1 / 2 - ε) * m) ≤ (duration σ : ℝ)) := by
    apply probability_mono
    intro σ hσ
    have hx := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hσ)
    rw [Real.rpow_natCast] at hx
    exact hx.trans (by exact_mod_cast lastCount_duration m σ)
  rw [probability_not] at hm
  linarith

/-- Both probability conclusions on the literal matching family, together
with existence and duration equality for every actual run. K=m+2. -/
theorem random_fixed {c : ℝ} (hc : 10 ≤ c) (m : ℕ) :
    (∀ σ : Orders (m + 2),
      Nonempty (WolfeRun (MatchingWindow.orderOracle c (m + 2) (rank σ))
        (MatchingWindow.start c (m + 2)) (duration σ)) ∧
      ∀ N (run : WolfeRun (MatchingWindow.orderOracle c (m + 2) (rank σ))
        (MatchingWindow.start c (m + 2)) N), N = duration σ) ∧
    (2 * (3 / 2 : ℝ) ^ (m + 1) - 1 ≤ mean (fun σ : Orders (m + 2) => (duration σ : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → 1 - Real.exp (-2 * ε ^ 2 * m) ≤
      probability (fun σ : Orders (m + 2) => (2 : ℝ) ^ ((1 / 2 - ε) * m) ≤ (duration σ : ℝ))) :=
  ⟨fun σ => duration_is_actual hc (m + 2) σ,
    random_fixed_expectation (m + 1), fun _ hε => random_fixed_tail m hε⟩

/-- Explicit exponential cost and exponential failure rate, with epsilon=1/4. -/
theorem random_fixed_exponential (m : ℕ) :
    1 - Real.exp (-(m : ℝ) / 8) ≤
      probability (fun σ : Orders (m + 2) => (2 : ℝ) ^ ((m : ℝ) / 4) ≤ (duration σ : ℝ)) := by
  have hh := random_fixed_tail m (ε := 1 / 4) (by norm_num)
  have he : -2 * (1 / 4 : ℝ) ^ 2 * m = -(m : ℝ) / 8 := by ring
  have hp : (1 / 2 - (1 / 4 : ℝ)) * m = (m : ℝ) / 4 := by ring
  simpa only [he, hp] using hh

end
end SPLP.MatchingRandom
