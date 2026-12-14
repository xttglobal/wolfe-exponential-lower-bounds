/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterIncrementBits
import SPLP.CounterCoefficients

namespace SPLP.Counter

theorem ones_increment_below_iff {b m : ℕ} {ν r : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ j ∈ zeroBits b m, j ≤ ν) (hr : r < ν) :
    r ∈ ones b (m + 1) ↔ r ∈ ones b m := by
  rw [ones_increment hν hmax]
  simp [hr, ne_of_lt hr]

theorem corralSupport_increment_below {b m : ℕ} {ν j : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : j < ν) :
    corralSupport b (m + 1) j = corralSupport b m j := by
  unfold corralSupport
  rw [previousOne_increment_below hν hmax hj]
  congr 1
  ext r
  by_cases hr : r < previousOne b m j
  · have hrν := hr.trans_le (previousOne_le b m j) |>.trans hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr,
      ones_increment_below_iff hν hmax hrν]
  · simp [hr]

theorem corralSupport_increment_above {b m : ℕ} {ν j : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : ν ≤ j) :
    corralSupport b (m + 1) j = insert j (entering b m) := by
  have hf : Finset.univ.filter (fun r : Fin (b + 1) => r ≠ 0 ∧ r < ν ∧ r ∉ ones b (m + 1)) =
      Finset.univ.filter (fun r => r ≠ 0 ∧ r < ν ∧ r ∉ ones b m) := by
    ext r
    by_cases hr : r < ν
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr,
        ones_increment_below_iff hν hmax hr]
    · simp [hr]
  rw [corralSupport, previousOne_increment_above hν hmax hj, hf, entering_of_max_zero hν hmax]
  ext r
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem old_corralSupport_above {b m : ℕ} {ν j : Fin (b + 1)}
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : ν < j) :
    corralSupport b m j = insert j (entering b m) := by
  have hjB := after_max_zero_is_one hmax hj
  rw [(corralSupport_of_one hjB).2]
  ext r
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, entering_iff_not_one]
  by_cases hr0 : r = 0
  · subst r
    simp [ones]
  · by_cases hrB : r ∈ ones b m
    · simp [hr0, hrB]
    · have hrG : r ∈ zeroBits b m := by simp [zeroBits, hr0, hrB]
      have hrj := (hmax r hrG).trans_lt hj
      simp [hr0, hrB, hrj]

theorem corralSupport_increment_except {b m : ℕ} {ν j : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hj : j ≠ ν) :
    corralSupport b (m + 1) j = corralSupport b m j := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact corralSupport_increment_below hν hmax hlt
  · rw [corralSupport_increment_above hν hmax hgt.le, old_corralSupport_above hmax hgt]

/-- The entire next corral, uniformly in the growing and replacing cases.
The terminal all-one word is handled separately, since it has no zero bit. -/
theorem corralFamily_increment_of_zero {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) :
    corralFamily b (m + 1) = insert (entering b m)
      (insert ∅ (((corralIndices b m).erase ν).image (corralSupport b m))) := by
  have hm' := increment_nonterminal_of_zero hm hν hmax
  have hidx : corralIndices b (m + 1) = insert ν ((corralIndices b m).erase ν) := by
    rw [corralIndices_increment hm hν hmax]
    ext r
    by_cases hr : r = ν <;> simp [hr]
  have himage : ((corralIndices b m).erase ν).image (corralSupport b (m + 1)) =
      ((corralIndices b m).erase ν).image (corralSupport b m) := by
    apply Finset.image_congr
    intro j hj
    exact corralSupport_increment_except hν hmax (Finset.mem_erase.mp hj).1
  simp only [corralFamily, if_neg hm'.ne]
  rw [hidx, Finset.image_insert, himage, corralSupport_increment_above hν hmax le_rfl]
  have hνE : ν ∈ entering b m := (entering_iff_not_one ν).mpr (Finset.mem_filter.mp hν).2.2
  rw [Finset.insert_eq_of_mem hνE, Finset.insert_comm]

theorem corralFamily_erase_support {b m : ℕ} (hm : m < 2 ^ b) (ν : Fin (b + 1)) :
    (corralFamily b m).erase (corralSupport b m ν) =
      insert ∅ (((corralIndices b m).erase ν).image (corralSupport b m)) := by
  have hnonempty : corralSupport b m ν ≠ ∅ := by
    have h := (corralSupport_max b m ν).1
    intro heq
    simp [heq] at h
  ext S
  simp only [corralFamily, if_neg hm.ne, Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hne, rfl | ⟨j, hj, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨fun heq => hne (congrArg (corralSupport b m) heq), hj⟩, rfl⟩
  · rintro (rfl | ⟨j, ⟨hjne, hj⟩, rfl⟩)
    · exact ⟨Ne.symm hnonempty, Or.inl rfl⟩
    · refine ⟨fun h => hjne (corralSupport_injective b m h), Or.inr ⟨j, hj, rfl⟩⟩

/-- Case (A): exactly the old support indexed by the largest zero bit is
replaced by the entering support. -/
theorem corralFamily_increment_replace {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν)
    (_hactive : ν ∈ corralIndices b m) :
    corralFamily b (m + 1) = insert (entering b m) ((corralFamily b m).erase (corralSupport b m ν)) ∧
      corralSupport b (m + 1) ν = entering b m := by
  refine ⟨?_, ?_⟩
  · rw [corralFamily_erase_support hm, corralFamily_increment_of_zero hm hν hmax]
  · rw [corralSupport_increment_above hν hmax le_rfl]
    exact Finset.insert_eq_of_mem ((entering_iff_not_one ν).mpr (Finset.mem_filter.mp hν).2.2)

/-- Case (B), including the initial state whenever there is a zero bit:
there is no active support to remove and the corral grows by one. -/
theorem corralFamily_increment_grow {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hν : ν ∈ zeroBits b m) (hmax : ∀ r ∈ zeroBits b m, r ≤ ν)
    (hactive : ν ∉ corralIndices b m) :
    corralFamily b (m + 1) = insert (entering b m) (corralFamily b m) := by
  rw [corralFamily_increment_of_zero hm hν hmax, Finset.erase_eq_of_notMem hactive]
  simp [corralFamily, hm.ne]

theorem ones_of_no_zero {b m : ℕ} (hG : zeroBits b m = ∅) (r : Fin (b + 1)) :
    r ∈ ones b m ↔ r ≠ 0 := by
  constructor
  · intro h
    have := (Finset.mem_filter.mp h).2.1
    simpa using this
  · intro hr
    by_contra hB
    have h : r ∈ zeroBits b m := by simp [zeroBits, hr, hB]
    simp [hG] at h

theorem entering_of_no_zero {b m : ℕ} (hG : zeroBits b m = ∅) : entering b m = {0} := by
  ext r
  simp [entering_iff_not_one, ones_of_no_zero hG]

theorem terminal_of_no_zero {b m : ℕ} (hm : m < 2 ^ b) (hG : zeroBits b m = ∅) :
    m + 1 = 2 ^ b := by
  have heq : m = 2 ^ b - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have ht := Nat.testBit_two_pow_sub_succ (x := 0) (Nat.two_pow_pos b) i
    simp only [Nat.zero_add, Nat.zero_testBit, Bool.not_false, Bool.and_true] at ht
    rw [ht]
    by_cases hi : i < b
    · let r : Fin (b + 1) := ⟨b - i, by omega⟩
      have hr0 : r ≠ 0 := by apply Fin.ne_of_val_ne; dsimp [r]; omega
      have hrB := (ones_of_no_zero hG r).mpr hr0
      have hb := (Finset.mem_filter.mp hrB).2.2
      have hri : b - r.val = i := by dsimp [r]; omega
      simpa [hri, hi] using hb
    · rw [Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hi]
  have hp := Nat.two_pow_pos b
  omega

theorem corralIndices_of_no_zero {b m : ℕ} (hm : m < 2 ^ b) (hG : zeroBits b m = ∅) :
    corralIndices b m = Finset.univ.erase 0 := by
  ext r
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hr
    have hq := (prefixLength_bounds hm).1
    have hrq := (Finset.mem_filter.mp hr).2
    intro heq
    subst r
    simp at hrq
    omega
  · intro hr
    exact one_mem_corralIndices hm ((ones_of_no_zero hG r).mpr hr)

theorem corralSupport_of_no_zero {b m : ℕ} (hG : zeroBits b m = ∅) {j : Fin (b + 1)}
    (hj : j ≠ 0) : corralSupport b m j = {0, j} := by
  rw [(corralSupport_of_one ((ones_of_no_zero hG j).mpr hj)).2]
  have hf : Finset.univ.filter (fun r : Fin (b + 1) => r ≠ 0 ∧ r < j ∧ r ∉ ones b m) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro r _ hr
    exact hr.2.2 ((ones_of_no_zero hG r).mpr hr.1)
  rw [hf, Finset.union_empty]

/-- Case (C), also covering `k=1,m=0`: the all-one word adds `{1}` and
reaches the terminal corral. -/
theorem corralFamily_increment_terminal {b m : ℕ} (hm : m < 2 ^ b) (hG : zeroBits b m = ∅) :
    m + 1 = 2 ^ b ∧ entering b m = {0} ∧
    corralFamily b (m + 1) = insert (entering b m) (corralFamily b m) := by
  have ht := terminal_of_no_zero hm hG
  refine ⟨ht, entering_of_no_zero hG, ?_⟩
  rw [ht, entering_of_no_zero hG]
  simp only [corralFamily, if_true, if_neg hm.ne]
  rw [corralIndices_of_no_zero hm hG]
  have him : (Finset.univ.erase (0 : Fin (b + 1))).image (corralSupport b m) =
      (Finset.univ.erase (0 : Fin (b + 1))).image (fun j => ({0, j} : Finset (Fin (b + 1)))) := by
    apply Finset.image_congr
    intro j hj
    exact corralSupport_of_no_zero hG (Finset.mem_erase.mp hj).1
  rw [him]
  have hu : (Finset.univ : Finset (Fin (b + 1))) = insert 0 (Finset.univ.erase 0) := by simp
  conv_lhs => rw [hu, Finset.image_insert]
  exact Finset.insert_comm _ _ _

theorem no_active_zero_of_pivot_inactive {b m : ℕ} {ν : Fin (b + 1)}
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hν : ν ∉ corralIndices b m) :
    ∀ j ∈ corralIndices b m, j ∈ ones b m := by
  intro j hj
  by_contra hjB
  have hjq := (Finset.mem_filter.mp hj).2
  have hνq : ν.val < prefixLength b m := by
    simpa only [corralIndices, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hν
  have hj0 : j ≠ 0 := by
    intro h
    subst j
    simp at hjq
    omega
  have hjG : j ∈ zeroBits b m := by simp [zeroBits, hj0, hjB]
  have hle := hmax j hjG
  change j.val ≤ ν.val at hle
  omega

theorem growing_pivot_eq_prefix_pred {b m : ℕ} (hm : m < 2 ^ b) {ν : Fin (b + 1)}
    (hmax : ∀ r ∈ zeroBits b m, r ≤ ν) (hν : ν ∉ corralIndices b m) :
    prefixLength b m = ν.val + 1 := by
  have hq := prefixLength_le_max_zero_succ hm hmax
  have hνq : ν.val < prefixLength b m := by
    simpa only [corralIndices, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hν
  omega

/-- The increment lemma, as an exhaustive disjunction. In the second
branch the pivot is the actual maximum zero bit. Active pivots replace one
support; inactive pivots are exactly the coordinate before the old prefix
boundary and add one support. The first branch includes the `k=1` overlap. -/
theorem counter_increment {b m : ℕ} (hm : m < 2 ^ b) :
    (zeroBits b m = ∅ ∧ m + 1 = 2 ^ b ∧ entering b m = {0} ∧
      corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) ∨
    ∃ ν ∈ zeroBits b m, (∀ r ∈ zeroBits b m, r ≤ ν) ∧
      corralSupport b (m + 1) ν = entering b m ∧
      ((ν ∈ corralIndices b m ∧
        corralFamily b (m + 1) = insert (entering b m) ((corralFamily b m).erase (corralSupport b m ν))) ∨
       (ν ∉ corralIndices b m ∧ prefixLength b m = ν.val + 1 ∧
        (∀ j ∈ corralIndices b m, j ∈ ones b m) ∧
        corralFamily b (m + 1) = insert (entering b m) (corralFamily b m))) := by
  by_cases hG : zeroBits b m = ∅
  · exact Or.inl ⟨hG, corralFamily_increment_terminal hm hG⟩
  · have hne : (zeroBits b m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hG
    let ν := (zeroBits b m).max' hne
    have hν : ν ∈ zeroBits b m := Finset.max'_mem _ hne
    have hmax : ∀ r ∈ zeroBits b m, r ≤ ν := fun r hr => Finset.le_max' _ r hr
    refine Or.inr ⟨ν, hν, hmax, ?_, ?_⟩
    · rw [corralSupport_increment_above hν hmax le_rfl]
      exact Finset.insert_eq_of_mem ((entering_iff_not_one ν).mpr (Finset.mem_filter.mp hν).2.2)
    · by_cases hactive : ν ∈ corralIndices b m
      · exact Or.inl ⟨hactive, (corralFamily_increment_replace hm hν hmax hactive).1⟩
      · exact Or.inr ⟨hactive, growing_pivot_eq_prefix_pred hm hmax hactive,
          no_active_zero_of_pivot_inactive hmax hactive, corralFamily_increment_grow hm hν hmax hactive⟩

end SPLP.Counter
