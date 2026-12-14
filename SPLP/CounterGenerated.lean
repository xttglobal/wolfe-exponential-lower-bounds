/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCorral
import Mathlib.Combinatorics.Colex

namespace SPLP.Counter

/-- The binary word whose entering set is a prescribed support containing zero. -/
def supportWord (b : ℕ) (S : Finset (Fin (b + 1))) : ℕ :=
  ∑ i ∈ (Finset.univ.filter (fun r : Fin (b + 1) => r ≠ 0 ∧ r ∉ S)).image
    (fun r => b - r.val), 2 ^ i

theorem supportWord_bit {b : ℕ} (S : Finset (Fin (b + 1))) (i : ℕ) :
    (supportWord b S).testBit i = true ↔
      ∃ r : Fin (b + 1), r ≠ 0 ∧ r ∉ S ∧ b - r.val = i := by
  have heq := Finset.toFinset_bitIndices_sum_two_pow
    ((Finset.univ.filter (fun r : Fin (b + 1) => r ≠ 0 ∧ r ∉ S)).image (fun r => b - r.val))
  have hm := Finset.ext_iff.mp heq i
  simpa only [supportWord, List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, and_assoc] using hm

theorem supportWord_coordinate {b : ℕ} (S : Finset (Fin (b + 1)))
    (r : Fin (b + 1)) (hr : r ≠ 0) :
    (supportWord b S).testBit (b - r.val) = true ↔ r ∉ S := by
  rw [supportWord_bit]
  constructor
  · rintro ⟨j, _, hj, heq⟩
    have : j = r := Fin.ext (by omega)
    simpa [this] using hj
  · intro h
    exact ⟨r, hr, h, rfl⟩

theorem supportWord_high {b : ℕ} (S : Finset (Fin (b + 1))) {i : ℕ} (hi : b ≤ i) :
    (supportWord b S).testBit i = false := by
  cases h : (supportWord b S).testBit i with
  | false => rfl
  | true =>
    obtain ⟨r, hr, _, heq⟩ := (supportWord_bit S i).mp h
    have hr0 : r.val ≠ 0 := by simpa using hr
    omega

theorem supportWord_lt (b : ℕ) (S : Finset (Fin (b + 1))) : supportWord b S < 2 ^ b := by
  apply Nat.lt_of_testBit b (supportWord_high S le_rfl) (by simp)
  intro i hi
  rw [supportWord_high S hi.le, Nat.testBit_two_pow_of_ne (by omega)]

theorem entering_supportWord {b : ℕ} (S : Finset (Fin (b + 1))) (hS : 0 ∈ S) :
    entering b (supportWord b S) = S := by
  ext r
  by_cases hr : r = 0
  · subst r
    simp [entering, hS]
  · have hr0 : r.val ≠ 0 := by simpa using hr
    have hb := supportWord_coordinate S r hr
    simp only [entering, Finset.mem_filter, Finset.mem_univ, true_and, hr0, false_or]
    cases hh : (supportWord b S).testBit (b - r.val) <;> simp_all

/-- An active corral support was generated strictly before the current counter word. -/
theorem corralSupport_generated {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ corralIndices b m) :
    ∃ t < m, entering b t = corralSupport b m j := by
  let S := corralSupport b m j
  let p := previousOne b m j
  have hpB := previousOne_mem hm hj
  have hp0 : p ≠ 0 := by
    have := (Finset.mem_filter.mp hpB).2.1
    simpa [p] using this
  have hpbit : m.testBit (b - p.val) = true := (Finset.mem_filter.mp hpB).2.2
  have hpS : p ∈ S := by simp [S, p, corralSupport]
  have htp : (supportWord b S).testBit (b - p.val) = false := by
    have h := supportWord_coordinate S p hp0
    cases hh : (supportWord b S).testBit (b - p.val) <;> simp_all
  refine ⟨supportWord b S, Nat.lt_of_testBit (b - p.val) htp hpbit ?_,
    entering_supportWord S (by simp [S, corralSupport])⟩
  intro i hi
  by_cases hib : b ≤ i
  · rw [supportWord_high S hib, Nat.testBit_eq_false_of_lt
      (hm.trans_le (Nat.pow_le_pow_right (by decide) hib))]
  · let r : Fin (b + 1) := ⟨b - i, by omega⟩
    have hr0 : r ≠ 0 := by apply Fin.ne_of_val_ne; dsimp [r]; omega
    have hri : b - r.val = i := by dsimp [r]; omega
    have hrp : r < p := by change b - i < p.val; omega
    have hrj : r ≠ j := ne_of_lt (hrp.trans_le (previousOne_le b m j))
    have hrS : r ∈ S ↔ r ∉ ones b m := by
      change r < previousOne b m j at hrp
      simp [S, corralSupport, hr0, hrj, ne_of_lt hrp, hrp]
    have hcoord := supportWord_coordinate S r hr0
    simp only [hrS, not_not] at hcoord
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, hri] at hcoord
    cases ht : (supportWord b S).testBit i <;> cases hm' : m.testBit i <;> simp_all

theorem corralFamily_generated {b m : ℕ} (hm : m ≤ 2 ^ b)
    {S : Finset (Fin (b + 1))} (hS : S ∈ corralFamily b m) :
    S = ∅ ∨ ∃ t < m, entering b t = S := by
  by_cases hterm : m = 2 ^ b
  · simp only [corralFamily, hterm, if_true, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hS
    rcases hS with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨supportWord b {0, j}, by rw [hterm]; exact supportWord_lt b _,
        entering_supportWord _ (by simp)⟩
  · simp only [corralFamily, hterm, if_false, Finset.mem_insert, Finset.mem_image] at hS
    rcases hS with h | ⟨j, hj, rfl⟩
    · exact Or.inl h
    · exact Or.inr (corralSupport_generated (lt_of_le_of_ne hm hterm) hj)

end SPLP.Counter
