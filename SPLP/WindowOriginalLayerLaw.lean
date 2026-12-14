/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTraceHistory
import SPLP.WindowConditionalLayerComparison

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def sampleInitialCoin (n : ℕ) (w : CoinIndex n → Bool) : Bool :=
  w (⟨0, pow_pos (by decide) n⟩, Fin.last n)

def sampleTopAfterInitial {n : ℕ} (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) : ℕ :=
  (sample n F w).pivots.count (Fin.last n) - (if sampleInitialCoin n w = true then 1 else 0)

theorem sample_firstTop {n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : CoinIndex (n + 1) → Bool) :
    firstCountsAt (Fin.last (n + 1)) (sample (n + 1) F w).pivots = sampleInitialCoin (n + 1) w := by
  have hn : coinTape (n + 1) w ≠ [] := by
    intro hh
    have hl := coinTape_length (n + 1) w
    rw [hh] at hl
    have hp : 0 < 2 ^ (n + 1) := pow_pos (by decide) _
    simp only [List.length_nil] at hl
    omega
  have hh := firstCountsAt_top_runTape F ((coinTape (n + 1) w).head hn) (coinTape (n + 1) w).tail
  rw [List.cons_head_tail] at hh
  change firstCountsAt _ (sample (n + 1) F w).pivots = _ at hh
  rw [hh]
  have hz : F.gamma (Fin.last (n + 1)) = 0 := by simpa using hF (Fin.last (n + 1))
  simp [mem_fixedSupport, hz, coinTape, List.head_ofFn, sampleInitialCoin]

theorem flat_firstTop {depth n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : BlockCoinIndex depth (n + 1) → Bool) :
    firstCountsAt (Fin.last (n + 1)) (runBlocks lowerFirstBlock F (blockWords w)).pivots =
      w (initialTopIndex depth (n + 1)) := by
  simp [blockWords, List.ofFn_succ, firstCountsAt_top_lowerFirstBlocks,
    topSelected_natural F hF, initialTopIndex]

/-- Natural subtraction in G-B agrees with subtraction of the actual
initial update: that update is always included in the top count. -/
theorem sample_initial_le_top_count {n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : CoinIndex (n + 1) → Bool) :
    (if sampleInitialCoin (n + 1) w = true then 1 else 0) ≤
      (sample (n + 1) F w).pivots.count (Fin.last (n + 1)) := by
  rw [← sample_firstTop F hF]
  generalize (sample (n + 1) F w).pivots = ps
  cases ps with
  | nil => simp [firstCountsAt]
  | cons ν ps =>
    by_cases hν : ν = Fin.last (n + 1) <;> simp [firstCountsAt, Fin.le_last, hν]

/-- Joint transport retains the whole lower trace, the actual first top
coin, and the actual top-pivot count after subtracting that coin. -/
theorem flat_original_layer_law {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (f : TracedResult (n + 1) → Bool → ℕ → ℝ) (hcap : 2 ^ (n + 1) ≤ depth + 1) :
    FiniteCoins.expectation b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      f (runCallTrace F.dropLast (lowerDrivingTape w)) (w (initialTopIndex depth (n + 1)))
        (topCountAfterInitial F w)) =
      FiniteCoins.expectation b (fun w : CoinIndex (n + 1) → Bool =>
        f (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w)
          (sampleTopAfterInitial F w)) := by
  have hh := flat_trace_joint_law b depth F (fun lower out =>
    f lower (firstCountsAt (Fin.last (n + 1)) out.pivots)
      (out.pivots.count (Fin.last (n + 1)) -
        (if firstCountsAt (Fin.last (n + 1)) out.pivots = true then 1 else 0))) hcap
  simpa only [flat_firstTop F hF, sample_firstTop F hF, topCountAfterInitial, sampleTopAfterInitial] using hh

theorem flat_original_layer_mass {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (P : TracedResult (n + 1) → Bool → ℕ → Prop) (hcap : 2 ^ (n + 1) ≤ depth + 1) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      P (runCallTrace F.dropLast (lowerDrivingTape w)) (w (initialTopIndex depth (n + 1)))
        (topCountAfterInitial F w)) =
      FiniteCoins.mass b (fun w : CoinIndex (n + 1) → Bool =>
        P (tracedSample (n + 1) F w).dropLast (sampleInitialCoin (n + 1) w)
          (sampleTopAfterInitial F w)) := by
  simpa only [FiniteCoins.mass_eq_expectation_indicator] using
    flat_original_layer_law b depth F hF (fun lower B G => if P lower B G then 1 else 0) hcap

/-- Deleting top calls gives the full law of the fresh lower process,
including all its entering states/supports, not only its final result. -/
theorem sample_lowerTrace_law {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 2)))
    (f : TracedResult (n + 1) → ℝ) :
    FiniteCoins.expectation b (fun w => f (tracedSample (n + 1) F w).dropLast) =
      FiniteCoins.expectation b (fun w => f (tracedSample n F.dropLast w)) := by
  calc
    _ = FiniteCoins.listExpectation b (2 ^ (n + 1))
        (fun ws => f (runTraceBlocks lowerTraceBlock F ws).dropLast) :=
      (lowerTraceBlocks_sample_law b _ F (fun out => f out.dropLast) le_rfl).symm
    _ = FiniteCoins.listExpectation b (2 ^ (n + 1))
        (fun ws => f (runCallTrace F.dropLast (ws.map (fun w i => blockWord w true i.castSucc)))) := by
      apply FiniteCoins.listExpectation_congr
      intro ws _
      rw [lowerTraceBlocks_dropLast]
    _ = FiniteCoins.listExpectation b (2 ^ (n + 1)) (fun ws => f (runCallTrace F.dropLast ws)) :=
      lower_word_list_law b _ (fun ws => f (runCallTrace F.dropLast ws))
    _ = phaseTraceExpectation b F.dropLast f := by
      change traceExpectation b (2 ^ (n + 1)) F.dropLast f = _
      rw [pow_succ, Nat.mul_two, traceExpectation_pad b (2 ^ n) (2 ^ n) F.dropLast f le_rfl]
      rfl
    _ = _ := (tracedSample_expectation b F.dropLast f).symm

end
end SPLP.Window.Fresh
