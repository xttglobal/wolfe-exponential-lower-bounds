/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCoinTape
import SPLP.FiniteBiasedCoins

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- One independent coin per call and coordinate, up to the proved cap. -/
abbrev CoinIndex (n : ℕ) := Fin (2 ^ n) × Fin (n + 1)

def coinTape (n : ℕ) (w : CoinIndex n → Bool) : List (Fin (n + 1) → Bool) :=
  List.ofFn (fun t : Fin (2 ^ n) => fun i => w (t, i))

@[simp] theorem coinTape_length (n : ℕ) (w : CoinIndex n → Bool) : (coinTape n w).length = 2 ^ n := by
  simp [coinTape]

def sample (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) : Result (n + 1) :=
  runTape F (coinTape n w)

def duration (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) : ℕ :=
  (sample n F w).pivots.length + 1

theorem sample_finished (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    (sample n F w).finished = true :=
  runTape_finishes F (coinTape n w) (by simp)

theorem sample_execution (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    Execution F (coinTape n w) (sample n F w).terminal (sample n F w).pivots :=
  runTape_execution F (coinTape n w) (by simp)

theorem sample_phase (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    Phase F (sample n F w).terminal (duration n F w) := (sample_execution n F w).toPhase

theorem sample_duration_bounds (n : ℕ) (F : Rows (Fin (n + 1))) (w : CoinIndex n → Bool) :
    1 ≤ duration n F w ∧ duration n F w ≤ 2 ^ n :=
  runTape_calls_bound F (coinTape n w) (by simp)

/-- All probability weight is on completed executions. Together with
the normalized nonnegative product weights this defines the finite phase law. -/
theorem sample_finished_mass (b : ℝ) (n : ℕ) (F : Rows (Fin (n + 1))) :
    FiniteCoins.mass b (fun w => (sample n F w).finished = true) = 1 := by
  calc
    _ = FiniteCoins.mass b (fun _ : CoinIndex n → Bool => True) :=
      FiniteCoins.mass_congr b _ _ (fun w => iff_true_intro (sample_finished n F w))
    _ = 1 := FiniteCoins.mass_true b

end
end SPLP.Window.Fresh
