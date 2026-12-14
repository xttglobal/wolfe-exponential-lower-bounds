/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterAcceptedBitBounds
import SPLP.CounterTerminal

namespace SPLP.Counter
open Encoding RatioCertificate
noncomputable section

theorem terminalWeights_integer_scaled (b : ℕ) (i : Option (Fin (b+1))) :
    IntegerScaled (widthProduct (b+1)) (terminalWeights 3 b i) := by
  have hinv (r : Fin (b+1)) : IntegerScaled (widthProduct (b+1)) ((widths 3 b r)⁻¹) := by
    change IntegerScaled _ ((width 3 (r.val+1))⁻¹)
    rw [← widthNat_cast]
    exact IntegerScaled.inv_of_dvd (by unfold widthNat; positivity)
      (widthNat_dvd_product (by omega) (Nat.succ_le_of_lt r.isLt))
  cases i with
  | none => exact (IntegerScaled.one _).sub (hinv 0)
  | some j =>
    change IntegerScaled _ (if j = 0 then _ else _)
    split_ifs
    · exact (hinv 0).sub (IntegerScaled.sum _ (fun r _ => hinv r))
    · exact hinv j

theorem terminalWeights_abs_le_one (b : ℕ) (i : Option (Fin (b+1))) :
    |terminalWeights 3 b i| ≤ 1 := by
  have hp := terminalWeights_pos (c := 3) (by norm_num) b
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hp j).le) (Finset.mem_univ i)
  rw [terminalWeights_sum 3 b] at h
  rwa [abs_of_pos (hp i)]

def TerminalBitBound (b B : ℕ) : Prop :=
  (∀ i, ∃ z : ℚ, (z : ℝ) = terminalWeights 3 b i ∧ componentBits z ≤ B) ∧
  (∀ r, ∃ z : ℚ, (z : ℝ) = closedPoint 3 b (2^b) r ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = ‖closedPoint 3 b (2^b)‖^2 ∧ componentBits z ≤ B) ∧
  (∀ v, ∃ z : ℚ, (z : ℝ) = inner ℝ v (closedPoint 3 b (2^b)) ∧ componentBits z ≤ B) ∧
  (∃ z : ℚ, (z : ℝ) = ‖closedPoint 3 b (2^b)‖^2 -
    inner ℝ (boxOracle 3 b (closedPoint 3 b (2^b))) (closedPoint 3 b (2^b)) ∧ componentBits z ≤ B)

theorem terminal_measurement_bits (b B : ℕ) (hB : 1 ≤ B) (hH : widthProduct (b+1) < 2^B) :
    TerminalBitBound b B := by
  have hz : componentBits (0 : ℚ) = 1 := by norm_num [componentBits] <;> decide
  have hzero : componentBits (0 : ℚ) ≤ B := by rw [hz]; exact hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := (terminalWeights_integer_scaled b i).fractionBound (widthProduct_pos _)
      (le_refl _) (M := 1) (by decide) (by simpa only [Nat.cast_one] using terminalWeights_abs_le_one b i)
    simp only [one_mul] at h
    exact componentBits_of_fractionBound h hH
  · intro r
    exact ⟨0, by simp [closedPoint], hzero⟩
  · exact ⟨0, by simp [closedPoint], hzero⟩
  · intro v
    exact ⟨0, by simp [closedPoint], hzero⟩
  · exact ⟨0, by simp [closedPoint], hzero⟩

theorem terminal_measurements8 : TerminalBitBound 7 102 := by
  apply terminal_measurement_bits _ _ (by decide)
  norm_num [widthProduct, widthNat, Finset.prod_range_succ]

theorem terminal_measurements12 : TerminalBitBound 11 227 := by
  apply terminal_measurement_bits _ _ (by decide)
  norm_num [widthProduct, widthNat, Finset.prod_range_succ]

end
end SPLP.Counter
