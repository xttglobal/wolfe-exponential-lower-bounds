/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTrialPrefixCounts
import SPLP.FiniteBernoulliComparisonLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Number of literal top pivots after subtracting the actual initial B. -/
def topCountAfterInitial {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : ℕ :=
  (runBlocks lowerFirstBlock F (blockWords w)).pivots.count (Fin.last n) -
    (if w (initialTopIndex depth n) = true then 1 else 0)

theorem trialPrefixWins_le_successful {depth m n : ℕ} (F : Rows (Fin (n + 1)))
    (rs : Fin m → Fin n) (horder : StrictAnti rs) (hnz : ∀ j, (rs j).val ≠ 0)
    (w : BlockCoinIndex depth n → Bool)
    (hc : ∀ j, firstCountsAt (rs j) (runTape F.dropLast (lowerDrivingTape w)).pivots = true) :
    trialPrefixWins F rs m w ≤ (successfulIntervalTrials F w).card := by
  have he : trialPrefixWins F rs m w =
      (Finset.univ.filter (fun j : Fin m => intervalTrialUpdate F (rs j) w)).card := by
    simp only [trialPrefixWins, prefixOutcomeCount, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp
  rw [he]
  apply Finset.card_le_card_of_injOn rs
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz j, hc j, (Finset.mem_filter.mp hj).2⟩
  · exact horder.injective.injOn

theorem trialPrefixWins_le_top_count {depth m n : ℕ} (F : Rows (Fin (n + 2)))
    (hF : NaturalGamma F) (rs : Fin m → Fin (n + 1)) (horder : StrictAnti rs)
    (hnz : ∀ j, (rs j).val ≠ 0) (w : BlockCoinIndex depth (n + 1) → Bool)
    (hc : ∀ j, firstCountsAt (rs j) (runTape F.dropLast (lowerDrivingTape w)).pivots = true) :
    trialPrefixWins F rs m w ≤ topCountAfterInitial F w :=
  (trialPrefixWins_le_successful F rs horder hnz w hc).trans
    (successfulIntervalTrials_le_top_count_sub_initial F hF w)

/-- Complete conditional comparison for an explicitly ordered collection
of counted first-effective lower coins. No independent trial sequence is
postulated: the success-count fibre bounds are discharged by actual execution. -/
theorem ordered_counted_trials_comparison {depth m n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (rs : Fin m → Fin (n + 1)) (horder : StrictAnti rs) (hnz : ∀ j, (rs j).val ≠ 0)
    (Q : (List (Fin (n + 1) → Bool) × Bool) → Prop)
    (hcount : ∀ obs, Q obs → ∀ j, firstCountsAt (rs j) (runTape F.dropLast obs.1).pivots = true)
    (hfinish : ∀ obs, Q obs → (runTape F.dropLast obs.1).finished = true) (t : ℕ) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))) ∧ topCountAfterInitial F w < t) ≤
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1)))) *
        FiniteCoins.mass (b ^ 2) (fun v : Fin m → Bool => FiniteCoins.wordCount v < t) := by
  have hp : 0 ≤ b ^ 2 := sq_nonneg b
  have hp1 : b ^ 2 ≤ 1 := by nlinarith
  have hh := FiniteCoins.sequential_binomial_comparison b (b ^ 2) hp hp1
    (fun w : BlockCoinIndex depth (n + 1) → Bool => Q (lowerDrivingTape w, w (initialTopIndex depth (n + 1))))
    (trialPrefixWins F rs) (orderedTrialBit F rs)
    (fun w _ => prefixOutcomeCount_zero rs _) m
    (fun i hi w _ => trialPrefixWins_step F rs i hi w)
    (fun i hi u => orderedTrial_count_fibre_mass hb hb1 F hF rs horder hnz Q hcount hfinish i hi u) t
  refine (FiniteCoins.mass_mono hb hb1 ?_).trans hh
  intro w hw
  exact ⟨hw.1, (trialPrefixWins_le_top_count F hF rs horder hnz w (hcount _ hw.1)).trans_lt hw.2⟩

end
end SPLP.Window.Fresh
