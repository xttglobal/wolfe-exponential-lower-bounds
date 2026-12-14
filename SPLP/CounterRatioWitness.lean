/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRatioCover8
import SPLP.CounterRatioCover12

namespace SPLP.RatioCertificate
open Counter
noncomputable section

def ratioWitness8 : ℚ :=
  126703291658725985907409668305 / 27946083862230547761278655093156

def ratioWitness12 : ℚ :=
  102288929499054634435017629135591832899076951595095686352461706718675 /
    1811126829494954294892156815202380880963091483103422923297794200739638376

theorem ratioWitness8_bits : componentBits ratioWitness8 = 105 := by
  norm_num [componentBits, ratioWitness8] <;> decide
theorem ratioWitness12_bits : componentBits ratioWitness12 = 241 := by
  norm_num [componentBits, ratioWitness12] <;> decide

theorem ratioWitness8_active :
    (6 : Fin 8) ∈ corralIndices 7 61 ∧ (6 : Fin 8) ∉ ones 7 61 ∧
    (∀ j ∈ corralIndices 7 61, j ∉ ones 7 61 → j ≤ (6 : Fin 8)) := by decide

theorem ratioWitness12_active :
    (10 : Fin 12) ∈ corralIndices 11 1021 ∧ (10 : Fin 12) ∉ ones 11 1021 ∧
    (∀ j ∈ corralIndices 11 1021, j ∉ ones 11 1021 → j ≤ (10 : Fin 12)) := by decide

theorem ratioWitness8_value : correctionRatio 3 7 61 (6 : Fin 8) = (ratioWitness8 : ℝ) := by
  rw [correctionRatio_interval (by decide : 61 < 2^7)
    ratioWitness8_active.1 ratioWitness8_active.2.1]
  have hq : prefixLength 7 61 = 2 := by decide
  have hB : bitSet 7 61 = {3,4,5,6,8} := by decide
  rw [hq, hB]
  norm_num [intervalRatio, intervalMoment, bitIndicator, Finset.sum_Icc_succ_top,
    prefixWidth, prefixWidthSq, width, Finset.sum_range_succ, splitCorrectionRatio, ratioWitness8]

theorem ratioWitness12_value : correctionRatio 3 11 1021 (10 : Fin 12) = (ratioWitness12 : ℝ) := by
  rw [correctionRatio_interval (by decide : 1021 < 2^11)
    ratioWitness12_active.1 ratioWitness12_active.2.1]
  have hq : prefixLength 11 1021 = 2 := by decide
  have hB : bitSet 11 1021 = {3,4,5,6,7,8,9,10,12} := by decide
  rw [hq, hB]
  norm_num [intervalRatio, intervalMoment, bitIndicator, Finset.sum_Icc_succ_top,
    prefixWidth, prefixWidthSq, width, Finset.sum_range_succ, splitCorrectionRatio, ratioWitness12]

/-- The attaining rational is Wolfe's unique selected ratio, not merely an
unselected test value at the same state. -/
theorem ratioWitness8_selected :
    let j : {j : Fin 8 // j ∈ corralIndices 7 61} := ⟨6, ratioWitness8_active.1⟩
    (ratioWitness8 : ℝ) = warmWeights 3 7 61 (some (some j)) /
      (warmWeights 3 7 61 (some (some j)) - projectedWeights 3 7 61 (some (some j))) ∧
    (∀ i, projectedWeights 3 7 61 i ≤ 0 → i ≠ some (some j) →
      (ratioWitness8 : ℝ) < warmWeights 3 7 61 i /
        (warmWeights 3 7 61 i - projectedWeights 3 7 61 i)) := by
  dsimp only
  constructor
  · rw [actual_correctionRatio _ _ _ _ ratioWitness8_active.2.1, ratioWitness8_value]
  · have h := (correctionRatio_unique_minimum (c := 3) (by norm_num)
      (by decide : 61 < 2^7) ⟨6, ratioWitness8_active.1⟩
      ratioWitness8_active.2.1 ratioWitness8_active.2.2).2.2
    rwa [ratioWitness8_value] at h

theorem ratioWitness12_selected :
    let j : {j : Fin 12 // j ∈ corralIndices 11 1021} := ⟨10, ratioWitness12_active.1⟩
    (ratioWitness12 : ℝ) = warmWeights 3 11 1021 (some (some j)) /
      (warmWeights 3 11 1021 (some (some j)) - projectedWeights 3 11 1021 (some (some j))) ∧
    (∀ i, projectedWeights 3 11 1021 i ≤ 0 → i ≠ some (some j) →
      (ratioWitness12 : ℝ) < warmWeights 3 11 1021 i /
        (warmWeights 3 11 1021 i - projectedWeights 3 11 1021 i)) := by
  dsimp only
  constructor
  · rw [actual_correctionRatio _ _ _ _ ratioWitness12_active.2.1, ratioWitness12_value]
  · have h := (correctionRatio_unique_minimum (c := 3) (by norm_num)
      (by decide : 1021 < 2^11) ⟨10, ratioWitness12_active.1⟩
      ratioWitness12_active.2.1 ratioWitness12_active.2.2).2.2
    rwa [ratioWitness12_value] at h

/-- Reduced component lengths of all correction-ratio candidates across
the full nonterminal state range. -/
def ratioBitLengths (b : ℕ) : Set ℕ := {B | ∃ m, m < 2^b ∧
  ∃ r : Fin (b+1), r ∈ corralIndices b m ∧ r ∉ ones b m ∧
  ∃ z : ℚ, (z : ℝ) = correctionRatio 3 b m r ∧ componentBits z = B}

theorem ratio8_component_maximum : IsGreatest (ratioBitLengths 7) 105 := by
  constructor
  · exact ⟨61, by decide, 6, ratioWitness8_active.1, ratioWitness8_active.2.1,
      ratioWitness8, ratioWitness8_value.symm, ratioWitness8_bits⟩
  · rintro B ⟨m, hm, r, hr, hrB, z, hz, hbits⟩
    obtain ⟨z', hz', hb⟩ := actual_ratio8_component_bound hm hr hrB
    have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
    simpa only [← heq, hbits] using hb

theorem ratio12_component_maximum : IsGreatest (ratioBitLengths 11) 241 := by
  constructor
  · exact ⟨1021, by decide, 10, ratioWitness12_active.1, ratioWitness12_active.2.1,
      ratioWitness12, ratioWitness12_value.symm, ratioWitness12_bits⟩
  · rintro B ⟨m, hm, r, hr, hrB, z, hz, hbits⟩
    obtain ⟨z', hz', hb⟩ := actual_ratio12_component_bound hm hr hrB
    have heq : z = z' := by exact_mod_cast hz.trans hz'.symm
    simpa only [← heq, hbits] using hb

end
end SPLP.RatioCertificate
