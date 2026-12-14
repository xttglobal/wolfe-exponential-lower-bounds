/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterGenerated

namespace SPLP.Counter

/-- Carries in binary increment, with no bound on the binary word. -/
theorem testBit_increment (m i : ℕ) :
    (m + 1).testBit i =
      if ∀ j < i, m.testBit j = true then !(m.testBit i) else m.testBit i := by
  induction i generalizing m with
  | zero =>
    simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    have hm := Nat.mod_two_eq_zero_or_one m
    rcases hm with hm | hm <;> simp [hm, Nat.add_mod]
  | succ i ih =>
    have hcarry : (∀ j < i + 1, m.testBit j = true) ↔
        m.testBit 0 = true ∧ ∀ j < i, (m / 2).testBit j = true := by
      constructor
      · intro h
        refine ⟨h 0 (by omega), ?_⟩
        intro j hj
        simpa only [Nat.testBit_add_one] using h (j + 1) (by omega)
      · rintro ⟨h0, h⟩ j hj
        cases j with
        | zero => exact h0
        | succ j => simpa only [Nat.testBit_succ] using h j (by omega)
    change (m + 1).testBit (i + 1) = _
    simp only [Nat.testBit_add_one]
    have hm := Nat.mod_two_eq_zero_or_one m
    rcases hm with hm | hm
    · have h0 : m.testBit 0 = false := by simp [Nat.testBit_eq_decide_div_mod_eq, hm]
      have hd : (m + 1) / 2 = m / 2 := by omega
      have hn : ¬∀ j < i + 1, m.testBit j = true := by
        intro h
        have := (hcarry.mp h).1
        simp [h0] at this
      simp only [hd, if_neg hn]
    · have h0 : m.testBit 0 = true := by simp [Nat.testBit_eq_decide_div_mod_eq, hm]
      have hd : (m + 1) / 2 = m / 2 + 1 := by omega
      rw [hd, ih]
      simp only [hcarry, h0, true_and]

/-- If `p` is the least zero bit, increment clears all lower bits, sets `p`,
and leaves all higher bits unchanged. -/
theorem testBit_increment_at_zero {m p : ℕ} (hp : m.testBit p = false)
    (hbelow : ∀ j < p, m.testBit j = true) (i : ℕ) :
    (m + 1).testBit i = if i < p then false else if i = p then true else m.testBit i := by
  rw [testBit_increment]
  by_cases hip : i < p
  · have hi := hbelow i hip
    have hcarry : ∀ j < i, m.testBit j = true := fun j hj => hbelow j (hj.trans hip)
    simp only [if_pos hcarry, if_pos hip, hi, Bool.not_true]
  · by_cases heq : i = p
    · subst i
      rw [if_pos hbelow]
      simp [hp]
    · have hcarry : ¬∀ j < i, m.testBit j = true := by
        intro h
        have hpi : p < i := by omega
        have := h p hpi
        simp [hp] at this
      simp [hip, heq, hcarry]

/-- Binary increment in the coordinate order of the manuscript. -/
theorem counter_bit_increment {b m : ℕ} {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m)
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν)
    (r : Fin (b + 1)) (hr0 : r ≠ 0) :
    (m + 1).testBit (b - r.val) =
      if r < ν then m.testBit (b - r.val) else if r = ν then true else false := by
  obtain ⟨_, hν0, hνB⟩ := Finset.mem_filter.mp hν
  have hνval : ν.val ≠ 0 := by simpa using hν0
  have hp : m.testBit (b - ν.val) = false := by
    simpa [ones, hν0] using hνB
  have hbelow : ∀ j < b - ν.val, m.testBit j = true := by
    intro j hj
    let s : Fin (b + 1) := ⟨b - j, by omega⟩
    have hs0 : s ≠ 0 := by apply Fin.ne_of_val_ne; dsimp [s]; omega
    have hsj : b - s.val = j := by dsimp [s]; omega
    cases hbit : m.testBit j with
    | true => rfl
    | false =>
      have hs : s ∈ zeroBits b m := by simp [zeroBits, ones, hs0, hsj, hbit]
      have hle := hmax s hs
      change b - j ≤ ν.val at hle
      omega
  have h := testBit_increment_at_zero hp hbelow (b - r.val)
  have hrval : r.val ≠ 0 := by simpa using hr0
  convert h using 1
  split_ifs <;> simp_all only [Fin.lt_def, Fin.ext_iff] <;> omega

theorem increment_nonterminal_of_zero {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) : m + 1 < 2 ^ b := by
  have hν0 := (Finset.mem_filter.mp hν).2.1
  have hνval : ν.val ≠ 0 := by simpa using hν0
  have hbit : (m + 1).testBit (b - ν.val) = true := by
    simpa using counter_bit_increment hν hmax ν hν0
  have hne : m + 1 ≠ 2 ^ b := by
    intro h
    rw [h, Nat.testBit_two_pow_of_ne (by omega)] at hbit
    contradiction
  omega

theorem ones_increment {b m : ℕ} {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) :
    ones b (m + 1) = insert ν ((ones b m).filter (· < ν)) := by
  ext r
  have hν0 := (Finset.mem_filter.mp hν).2.1
  have hνB := (Finset.mem_filter.mp hν).2.2
  by_cases hr0 : r = 0
  · subst r
    simp [ones, Ne.symm hν0]
  · have hrval : r.val ≠ 0 := by simpa using hr0
    have hbit := counter_bit_increment hν hmax r hr0
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, hbit,
      Finset.mem_insert]
    by_cases hrν : r < ν
    · simp [hrν, ne_of_lt hrν]
    · by_cases heq : r = ν <;> simp [hrν, heq, hν0]

theorem previousOne_increment_below {b m : ℕ} {ν j : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : j < ν) :
    previousOne b (m + 1) j = previousOne b m j := by
  unfold previousOne
  congr 1
  ext r
  rw [ones_increment hν hmax]
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ⟨hr, _⟩, hrj⟩
    · exact (not_le_of_gt hj hrj).elim
    · exact ⟨hr, hrj⟩
  · rintro ⟨hr, hrj⟩
    exact ⟨Or.inr ⟨hr, hrj.trans_lt hj⟩, hrj⟩

theorem previousOne_increment_above {b m : ℕ} {ν j : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : ν ≤ j) :
    previousOne b (m + 1) j = ν := by
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    have hrB := (Finset.mem_filter.mp hr).1
    rw [ones_increment hν hmax] at hrB
    rcases Finset.mem_insert.mp hrB with rfl | hrB
    · exact le_rfl
    · exact (Finset.mem_filter.mp hrB).2.le
  · apply Finset.le_sup (f := id)
    apply Finset.mem_filter.mpr
    refine ⟨?_, hj⟩
    rw [ones_increment hν hmax]
    exact Finset.mem_insert_self _ _

theorem after_max_zero_is_one {b m : ℕ} {ν r : Fin (b + 1)}
    (hmax : ∀ j ∈ zeroBits b m, j ≤ ν) (hr : ν < r) : r ∈ ones b m := by
  by_contra hn
  have hr0 : r ≠ 0 := by intro h; subst r; exact (not_lt_of_ge (Fin.zero_le ν)) hr
  have hrG : r ∈ zeroBits b m := by simp [zeroBits, hr0, hn]
  exact (not_le_of_gt hr) (hmax r hrG)

theorem prefixLength_le_max_zero_succ {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) : prefixLength b m ≤ ν.val + 1 := by
  by_cases hν : ν.val = b
  · have := (prefixLength_bounds hm).2
    omega
  · let r : Fin (b + 1) := ⟨ν.val + 1, by omega⟩
    have hrB := after_max_zero_is_one hmax (r := r) (by change ν.val < ν.val + 1; omega)
    have h := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨r, hrB, rfl⟩)
    dsimp [r] at h
    omega

theorem prefixLength_increment {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) :
    prefixLength b (m + 1) = min (prefixLength b m) ν.val := by
  have hm' := increment_nonterminal_of_zero hm hν hmax
  have hνB : ν ∈ ones b (m + 1) := by rw [ones_increment hν hmax]; simp
  have hνbound : prefixLength b (m + 1) ≤ ν.val := by
    have h := bitSet_after_prefix hm' _ (Finset.mem_image.mpr ⟨ν, hνB, rfl⟩)
    omega
  apply le_antisymm
  · apply le_min _ hνbound
    by_cases hm0 : m = 0
    · have h := (prefixLength_bounds hm').2
      simpa [prefixLength, hm0] using h
    · obtain ⟨j, hj, hjq⟩ := firstOne_mem hm0 hm
      by_cases hjν : j < ν
      · have hj' : j ∈ ones b (m + 1) := by
          rw [ones_increment hν hmax]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hjν⟩)
        have h := bitSet_after_prefix hm' _ (Finset.mem_image.mpr ⟨j, hj', rfl⟩)
        omega
      · exact hνbound.trans (show ν.val ≤ prefixLength b m by change ¬j.val < ν.val at hjν; omega)
  · obtain ⟨j, hj, hjq⟩ := firstOne_mem (by omega) hm'
    rw [ones_increment hν hmax] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← hjq]
      exact min_le_right _ _
    · have h := bitSet_after_prefix hm _ (Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, rfl⟩)
      exact (min_le_left _ _).trans (by omega)

theorem corralIndices_increment {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) :
    corralIndices b (m + 1) = insert ν (corralIndices b m) := by
  have hq := prefixLength_le_max_zero_succ hm hmax
  ext r
  simp only [corralIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    prefixLength_increment hm hν hmax, min_le_iff, Fin.ext_iff]
  omega

end SPLP.Counter
