/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTopUpdateIndices

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def prefixOutcomeCount {m n : ℕ} (rs : Fin m → Fin n) (i : ℕ) (v : Fin n → Bool) : ℕ :=
  ∑ j : Fin m, if j.val < i then (if v (rs j) then 1 else 0) else 0

theorem prefixOutcomeCount_zero {m n : ℕ} (rs : Fin m → Fin n) (v : Fin n → Bool) :
    prefixOutcomeCount rs 0 v = 0 := by simp [prefixOutcomeCount]

theorem prefixOutcomeCount_step {m n : ℕ} (rs : Fin m → Fin n) (i : ℕ)
    (hi : i < m) (v : Fin n → Bool) :
    prefixOutcomeCount rs (i + 1) v = prefixOutcomeCount rs i v +
      (if v (rs ⟨i, hi⟩) then 1 else 0) := by
  have he (j : Fin m) :
      (if j.val < i + 1 then (if v (rs j) then 1 else 0) else 0) =
        (if j.val < i then (if v (rs j) then 1 else 0) else 0) +
          (if j = ⟨i, hi⟩ then (if v (rs ⟨i, hi⟩) then 1 else 0) else 0) := by
    by_cases hj : j = ⟨i, hi⟩
    · subst j
      simp
    · have hv : j.val ≠ i := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < i
      · have hlt' : j.val < i + 1 := by omega
        simp [hj, hlt, hlt']
      · have hlt' : ¬j.val < i + 1 := by omega
        simp [hj, hlt, hlt']
  unfold prefixOutcomeCount
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

def trialPrefixWins {depth m n : ℕ} (F : Rows (Fin (n + 1))) (rs : Fin m → Fin n)
    (i : ℕ) (w : BlockCoinIndex depth n → Bool) : ℕ :=
  prefixOutcomeCount rs i (fun r => decide (intervalTrialUpdate F r w))

def orderedTrialBit {depth m n : ℕ} (F : Rows (Fin (n + 1))) (rs : Fin m → Fin n)
    (i : ℕ) (w : BlockCoinIndex depth n → Bool) : Bool :=
  if hi : i < m then decide (intervalTrialUpdate F (rs ⟨i, hi⟩) w) else false

theorem trialPrefixWins_step {depth m n : ℕ} (F : Rows (Fin (n + 1)))
    (rs : Fin m → Fin n) (i : ℕ) (hi : i < m) (w : BlockCoinIndex depth n → Bool) :
    trialPrefixWins F rs (i + 1) w = trialPrefixWins F rs i w +
      (if orderedTrialBit F rs i w then 1 else 0) := by
  unfold trialPrefixWins orderedTrialBit
  rw [dif_pos hi]
  exact prefixOutcomeCount_step rs i hi _

/-- A descending trial prefix is read from the concrete earlier-outcome
vector once its lower coins have counted. -/
theorem trialPrefixWins_earlier {depth m n : ℕ} (F : Rows (Fin (n + 1)))
    (rs : Fin m → Fin n) (horder : StrictAnti rs) (i : ℕ) (hi : i < m)
    (w : BlockCoinIndex depth n → Bool)
    (hc : ∀ j, firstCountsAt (rs j) (runTape F.dropLast (lowerDrivingTape w)).pivots = true) :
    trialPrefixWins F rs i w = prefixOutcomeCount rs i (earlierIntervalOutcomes F (rs ⟨i, hi⟩) w) := by
  unfold trialPrefixWins prefixOutcomeCount
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < i
  · have hrs : rs ⟨i, hi⟩ < rs j := horder hj
    simp [hj, earlierIntervalOutcomes, hrs, hc j]
  · simp [hj]

/-- The actual prefix count has the required conditional exposure bound
on every lower-tape/B event with the specified counted coordinates. -/
theorem orderedTrial_count_fibre_mass {depth m n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (rs : Fin m → Fin (n + 1)) (horder : StrictAnti rs) (hnz : ∀ j, (rs j).val ≠ 0)
    (Q : (List (Fin (n + 1) → Bool) × Bool) → Prop)
    (hcount : ∀ obs, Q obs → ∀ j, firstCountsAt (rs j) (runTape F.dropLast obs.1).pivots = true)
    (hfinish : ∀ obs, Q obs → (runTape F.dropLast obs.1).finished = true)
    (i : ℕ) (hi : i < m) (t : ℕ) :
    b ^ 2 * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ trialPrefixWins F rs i w = t) ≤
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      (Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ trialPrefixWins F rs i w = t) ∧
        orderedTrialBit F rs i w = true) := by
  let s := rs ⟨i, hi⟩
  let R := fun v : Fin (n + 1) → Bool => prefixOutcomeCount rs i v = t
  have hp (w : BlockCoinIndex depth (n + 1) → Bool) :
      ((Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ R (earlierIntervalOutcomes F s w)) ∧
        firstCountsAt s (runTape F.dropLast (lowerDrivingTape w)).pivots = true ∧
        (runTape F.dropLast (lowerDrivingTape w)).finished = true) ↔
      (Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ trialPrefixWins F rs i w = t) := by
    by_cases he : Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1)))
    · have hc := hcount _ he
      have hf := hfinish _ he
      have hh := trialPrefixWins_earlier F rs horder i hi w hc
      simp only [he, true_and, R, s, hc, hf, and_true]
      rw [hh]
    · simp [he]
  have hh := interval_trial_with_prior_outcomes_mass (depth := depth) hb hb1 F s hF (hnz ⟨i, hi⟩) Q R
  have hbase := FiniteCoins.mass_congr b _ _ hp
  rw [hbase] at hh
  refine hh.trans_eq ?_
  apply FiniteCoins.mass_congr
  intro w
  rw [hp]
  simp only [orderedTrialBit, dif_pos hi, decide_eq_true_eq, s]

end
end SPLP.Window.Fresh
