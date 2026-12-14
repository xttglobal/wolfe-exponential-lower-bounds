/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowOriginalLayerLaw

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The original fresh-call process satisfies the lower-tail comparison
on every whole-lower-trajectory/B event specifying the lower pivot record. -/
theorem original_layer_record_comparison {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (ps : List (Fin (n + 1)))
    (Q : TracedResult (n + 1) → Bool → Prop)
    (hrecord : ∀ lower B, Q lower B → lower.result.pivots = ps) (t : ℝ) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
      Q (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w) ∧
        (sampleTopAfterInitial F w : ℝ) < t) ≤
      FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
        Q (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w)) *
        FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount ps) → Bool =>
          (FiniteCoins.wordCount v : ℝ) < t) := by
  let depth := 2 ^ (n + 1)
  have hcap : 2 ^ (n + 1) ≤ depth + 1 := by
    dsimp only [depth]
    exact Nat.le_succ _
  have hlcap : 2 ^ n ≤ depth + 1 := by dsimp [depth]; rw [pow_succ]; omega
  have hf (w : BlockCoinIndex depth (n + 1) → Bool) :
      (runTape F.dropLast (lowerDrivingTape w)).finished = true :=
    runTape_finishes _ _ (by simpa only [lowerDrivingTape, List.length_ofFn] using hlcap)
  let E := fun obs : List (Fin (n + 1) → Bool) × Bool =>
    Q (runCallTrace F.dropLast obs.1) obs.2 ∧ (runTape F.dropLast obs.1).finished = true
  have hc := conditional_lower_record_comparison_real (depth := depth) hb hb1 F hF ps E
    (fun obs ho => by simpa only [runCallTrace_result] using hrecord _ _ ho.1)
    (fun _ ho => ho.2) t
  have hh :
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
        Q (runCallTrace F.dropLast (lowerDrivingTape w)) (w (initialTopIndex depth (n + 1))) ∧
          (topCountAfterInitial F w : ℝ) < t) ≤
        FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
          Q (runCallTrace F.dropLast (lowerDrivingTape w)) (w (initialTopIndex depth (n + 1)))) *
          FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount ps) → Bool =>
            (FiniteCoins.wordCount v : ℝ) < t) := by
    simpa only [E, hf, and_true] using hc
  rw [flat_original_layer_mass b depth F hF (fun lower B G => Q lower B ∧ (G : ℝ) < t) hcap,
    flat_original_layer_mass b depth F hF (fun lower B _ => Q lower B) hcap] at hh
  exact hh

/-- Conditional stochastic domination at every real threshold, on each
positive-mass complete lower-trajectory and first-top-coin fibre. -/
theorem original_layer_conditional_binomial {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (lower : TracedResult (n + 1)) (B : Bool)
    (hpos : 0 < FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
      (tracedSample (n + 1) F w).dropLast = lower ∧ sampleInitialCoin (n + 1) w = B)) (t : ℝ) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
      ((tracedSample (n + 1) F w).dropLast = lower ∧ sampleInitialCoin (n + 1) w = B) ∧
        (sampleTopAfterInitial F w : ℝ) < t) /
      FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
        (tracedSample (n + 1) F w).dropLast = lower ∧ sampleInitialCoin (n + 1) w = B) ≤
      FiniteCoins.mass (b ^ 2) (fun v : Fin (firstCount lower.result.pivots) → Bool =>
        (FiniteCoins.wordCount v : ℝ) < t) := by
  have hh := original_layer_record_comparison hb hb1 F hF lower.result.pivots
    (fun out coin => out = lower ∧ coin = B) (fun _ _ ho => by rw [ho.1]) t
  apply (div_le_iff₀ hpos).mpr
  simpa only [mul_comm] using hh

theorem original_initialCoin_independent {n : ℕ} (b : ℝ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (P : TracedResult (n + 1) → Prop) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
      P (tracedSample (n + 1) F w).dropLast ∧ sampleInitialCoin (n + 1) w = true) =
      b * FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
        P (tracedSample (n + 1) F w).dropLast) := by
  let depth := 2 ^ (n + 1)
  have hcap : 2 ^ (n + 1) ≤ depth + 1 := by
    dsimp only [depth]
    exact Nat.le_succ _
  have hh := initialCoin_mass b depth (n + 1) (fun tape => P (runCallTrace F.dropLast tape))
  rw [flat_original_layer_mass b depth F hF (fun lower B _ => P lower ∧ B = true) hcap,
    flat_original_layer_mass b depth F hF (fun lower _ _ => P lower) hcap] at hh
  exact hh

theorem original_initialCoin_bernoulli {n : ℕ} (b : ℝ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) :
    FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool => sampleInitialCoin (n + 1) w = true) = b := by
  simpa only [true_and, FiniteCoins.mass_true, mul_one] using
    original_initialCoin_independent b F hF (fun _ => True)

theorem original_firstCount_recursion {n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : CoinIndex (n + 1) → Bool) :
    firstCount (sample (n + 1) F w).pivots =
      firstCount (tracedSample (n + 1) F w).dropLast.result.pivots +
        (if sampleInitialCoin (n + 1) w = true then 1 else 0) := by
  rw [firstCount_split, sample_firstTop F hF]
  simp only [TracedResult.dropLast, tracedSample_result, Result.dropLast]

end
end SPLP.Window.Fresh
