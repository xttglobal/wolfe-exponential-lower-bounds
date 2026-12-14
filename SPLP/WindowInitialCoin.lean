/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFreshLowerLaw
import SPLP.FiniteCoinExposure
import SPLP.WindowExposurePath

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

abbrev BlockCoinIndex (depth n : ℕ) := Fin (depth + 1) × BlockIndex n

def initialTopIndex (depth n : ℕ) : BlockCoinIndex depth n := (0, false, Fin.last n)

def lowerDrivingTape {depth n : ℕ} (w : BlockCoinIndex depth n → Bool) : List (Fin n → Bool) :=
  List.ofFn (fun t i => w (t, true, i.castSucc))

/-- Even the complete lower driving sequence is insensitive to the
initial top bit. This is stronger than invariance of its final result. -/
theorem lowerDrivingTape_flip {depth n : ℕ} (w : BlockCoinIndex depth n → Bool) :
    lowerDrivingTape (FiniteCoins.flipAt w (initialTopIndex depth n)) = lowerDrivingTape w := by
  unfold lowerDrivingTape
  congr 1
  funext t i
  apply FiniteCoins.flipAt_other
  intro he
  have hh := congrArg (fun p : BlockCoinIndex depth n => p.2.1) he
  change true = false at hh
  cases hh

/-- Every event determined by the entire lower tape is independent of
the first top coin. No positivity of the conditioning event is required. -/
theorem initialCoin_mass (b : ℝ) (depth n : ℕ) (P : List (Fin n → Bool) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      P (lowerDrivingTape w) ∧ w (initialTopIndex depth n) = true) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) := by
  apply FiniteCoins.mass_exposed_bit b (fun _ => initialTopIndex depth n) (fun _ => rfl)
  intro w
  change P (lowerDrivingTape (FiniteCoins.flipAt w (initialTopIndex depth n))) ↔ P (lowerDrivingTape w)
  rw [lowerDrivingTape_flip]

theorem initialCoin_false_mass (b : ℝ) (depth n : ℕ) (P : List (Fin n → Bool) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      P (lowerDrivingTape w) ∧ w (initialTopIndex depth n) = false) =
      (1 - b) * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) := by
  have hh := FiniteCoins.mass_bool_split b
    (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w))
    (fun w => w (initialTopIndex depth n))
  rw [initialCoin_mass] at hh
  linarith

theorem initialCoin_conditional (b : ℝ) (depth n : ℕ) (P : List (Fin n → Bool) → Prop)
    (hpos : 0 < FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w))) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      P (lowerDrivingTape w) ∧ w (initialTopIndex depth n) = true) /
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) = b := by
  rw [initialCoin_mass]
  exact mul_div_cancel_right₀ b (ne_of_gt hpos)

theorem initialCoin_bernoulli (b : ℝ) (depth n : ℕ) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => w (initialTopIndex depth n) = true) = b := by
  simpa [FiniteCoins.mass_true] using initialCoin_mass b depth n (fun _ => True)

theorem initialCoin_observation {β : Type} (b : ℝ) (depth n : ℕ)
    (observe : List (Fin n → Bool) → β) (v : β) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      observe (lowerDrivingTape w) = v ∧ w (initialTopIndex depth n) = true) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => observe (lowerDrivingTape w) = v) :=
  initialCoin_mass b depth n (fun ws => observe ws = v)

theorem topSelected_natural {n : ℕ} (F : Rows (Fin (n + 2))) (hF : NaturalGamma F)
    (w : BlockIndex (n + 1) → Bool) : TopSelected F w ↔ w (false, Fin.last (n + 1)) = true := by
  have hz : F.gamma (Fin.last (n + 1)) = 0 := by simpa using hF (Fin.last (n + 1))
  simp [TopSelected, mem_fixedSupport, hz, blockWord]

/-- The independent coin is the actual first top decision for every
natural entry. The event may encode the entire lower trajectory. -/
theorem initialTop_mass {n : ℕ} (b : ℝ) (depth : ℕ)
    (F : Rows (Fin (n + 2))) (hF : NaturalGamma F) (P : List (Fin (n + 1) → Bool) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool =>
      P (lowerDrivingTape w) ∧ TopSelected F (fun i => w (0, i))) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w)) := by
  simpa only [topSelected_natural F hF, initialTopIndex] using initialCoin_mass b depth (n + 1) P

end
end SPLP.Window.Fresh
