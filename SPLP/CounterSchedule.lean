/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRun

/-! Exact corral sizes, exceptional growth cycles, and terminal entry times
for the full box proposition. -/

namespace SPLP.Counter
noncomputable section
open scoped Classical

theorem corralIndices_card (b m : ℕ) :
    (corralIndices b m).card = b + 1 - prefixLength b m := by
  calc
    (corralIndices b m).card = (Finset.Ico (prefixLength b m) (b + 1)).card := by
      apply Finset.card_bij (fun r _ => r.val)
      · intro r hr
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
      · intro r hr s hs h
        exact Fin.ext h
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        exact ⟨⟨i, hi'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩, rfl⟩
    _ = _ := Nat.card_Ico _ _

theorem corralSet_ncard_nonterminal {c : ℝ} (hc : 0 ≤ c) {b m : ℕ}
    (hm : m < 2 ^ b) :
    (corralSet c b m).ncard = b + 1 - prefixLength b m + 1 := by
  change (vertex (widths c b) '' (↑(corralFamily b m) : Set _)).ncard = _
  rw [← activeCorral_range c hm,
    Set.ncard_range_of_injective (activeCorral_affineIndependent hc b m).injective,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, corralIndices_card]

theorem corralSet_ncard_terminal {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (corralSet c b (2 ^ b)).ncard = b + 2 := by
  change (vertex (widths c b) '' (↑(corralFamily b (2 ^ b)) : Set _)).ncard = _
  rw [← terminalCorral_range, Set.ncard_range_of_injective (terminal_affineIndependent hc b).injective,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

theorem corralSet_ncard {c : ℝ} (hc : 3 ≤ c) {b m : ℕ}
    (hm0 : 0 < m) (hm : m ≤ 2 ^ b) :
    (corralSet c b m).ncard = m.log2 + 2 := by
  by_cases hterm : m = 2 ^ b
  · subst m
    rw [corralSet_ncard_terminal hc, Nat.log2_two_pow]
  · have hm' : m < 2 ^ b := by omega
    have hlog := (Nat.log2_lt (by omega : m ≠ 0)).mpr hm'
    rw [corralSet_ncard_nonterminal (by linarith) hm']
    simp only [prefixLength, if_neg (by omega : m ≠ 0)]
    omega

/-- The exceptional times in the printed statement, with subtraction avoided. -/
def growthTime (m : ℕ) : Prop := ∃ p : ℕ, m + 1 = 2 ^ p

theorem growthTime_iff (m : ℕ) : growthTime m ↔ ∃ p : ℕ, m = 2 ^ p - 1 := by
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, ?_⟩
  · omega
  · have := Nat.two_pow_pos p
    omega

/-- No zero bit is an active corral index exactly at the exceptional times. -/
theorem no_active_zero_iff_growthTime {b m : ℕ} (hm : m < 2 ^ b) :
    (∀ j ∈ corralIndices b m, j ∈ ones b m) ↔ growthTime m := by
  by_cases hm0 : m = 0
  · subst m
    simp only [corralIndices_initial, Finset.notMem_empty, false_implies, implies_true,
      true_iff]
    exact ⟨0, rfl⟩
  have hlog := (Nat.log2_lt hm0).mpr hm
  have hq : prefixLength b m = b - m.log2 := by simp [prefixLength, hm0]
  constructor
  · intro h
    let p := m.log2 + 1
    have hmp : m < 2 ^ p := (Nat.log2_lt hm0).mp (by dsimp [p]; omega)
    have heq : m = 2 ^ p - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbits := Nat.testBit_two_pow_sub_succ (x := 0) (Nat.two_pow_pos p) i
      simp only [Nat.zero_add, Nat.zero_testBit, Bool.not_false, Bool.and_true] at hbits
      rw [hbits]
      by_cases hip : i < p
      · let r : Fin (b + 1) := ⟨b - i, by dsimp [p] at hip; omega⟩
        have hr0 : r.val ≠ 0 := by dsimp [r, p] at *; omega
        have hri : b - r.val = i := by dsimp [r, p] at *; omega
        have hrC : r ∈ corralIndices b m := by
          simp only [corralIndices, Finset.mem_filter, Finset.mem_univ, true_and, hq]
          dsimp [r, p] at *
          omega
        have hb := (Finset.mem_filter.mp (h r hrC)).2.2
        simpa only [hri, hip, decide_true] using hb
      · rw [Nat.testBit_eq_false_of_lt (hmp.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : p ≤ i)))]
        simp [hip]
    exact ⟨p, by have := Nat.two_pow_pos p; omega⟩
  · rintro ⟨p, hp⟩ j hj
    have hmp : m < 2 ^ p := by omega
    have hlp := (Nat.log2_lt hm0).mpr hmp
    have hjq := (Finset.mem_filter.mp hj).2
    have hj0 : j ≠ 0 := by
      intro hz
      subst j
      simp only [Fin.val_zero] at hjq
      omega
    have hip : b - j.val < p := by omega
    have heq : m = 2 ^ p - 1 := by omega
    have hb := Nat.testBit_two_pow_sub_succ (x := 0) (Nat.two_pow_pos p) (b - j.val)
    simp only [Nat.zero_add, Nat.zero_testBit, Bool.not_false, Bool.and_true, hip, decide_true] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by simpa using hj0), heq ▸ hb⟩

/-- Exact growth/replacement schedule, including the initial and terminal cycles. -/
theorem counter_schedule {b m : ℕ} (hm : m < 2 ^ b) :
    (growthTime m ∧ corralFamily b (m + 1) = insert (entering b m) (corralFamily b m)) ∨
    (¬growthTime m ∧ ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b m},
      ν.val ∈ zeroBits b m ∧ (∀ r ∈ zeroBits b m, r ≤ ν.val) ∧
      corralFamily b (m + 1) = insert (entering b m)
        ((corralFamily b m).erase (corralSupport b m ν.val))) := by
  rcases counter_increment hm with ⟨hG, _, _, hgrow⟩ | ⟨ν, hν, hmax, _, hcases⟩
  · refine Or.inl ⟨(no_active_zero_iff_growthTime hm).mp ?_, hgrow⟩
    intro j hj
    apply (ones_of_no_zero hG j).mpr
    have hq := (prefixLength_bounds hm).1
    have hjq := (Finset.mem_filter.mp hj).2
    intro hz
    subst j
    simp only [Fin.val_zero] at hjq
    omega
  · rcases hcases with ⟨hactive, hreplace⟩ | ⟨_, _, hall, hgrow⟩
    · refine Or.inr ⟨?_, ⟨ν, hactive⟩, hν, hmax, hreplace⟩
      intro hg
      exact (Finset.mem_filter.mp hν).2.2
        ((no_active_zero_iff_growthTime hm).mpr hg ν hactive)
    · exact Or.inl ⟨(no_active_zero_iff_growthTime hm).mp hall, hgrow⟩

theorem counter_minor_schedule {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {B : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n) :
    (growthTime m ∧ B = Finset.univ ∧ n = 1) ∨
    (¬growthTime m ∧ ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b m},
      ν.val ∈ zeroBits b m ∧ (∀ r ∈ zeroBits b m, r ≤ ν.val) ∧
      B = Finset.univ \ {some (some ν)} ∧ n = 2) := by
  rcases counter_schedule hm with ⟨hg, hfamily⟩ | ⟨hg, ν, hν, hmax, _⟩
  · obtain ⟨hB, hn, _⟩ := (counter_minor_grow hc hm hfamily).2 B u n run
    exact Or.inl ⟨hg, hB, hn⟩
  · obtain ⟨hB, hn, _⟩ := (counter_minor_replace hc hm ν hν hmax).2 B u n run
    exact Or.inr ⟨hg, ν, hν, hmax, hB, hn⟩

/-- Distinct counter words generate distinct vertices (before the terminal word). -/
theorem entering_injective {b s t : ℕ} (hs : s < 2 ^ b) (ht : t < 2 ^ b)
    (h : entering b s = entering b t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · let r : Fin (b + 1) := ⟨b - i, by omega⟩
    have hr0 : r.val ≠ 0 := by dsimp [r]; omega
    have hri : b - r.val = i := by dsimp [r]; omega
    have hr := Finset.ext_iff.mp h r
    simp only [entering, Finset.mem_filter, Finset.mem_univ, true_and, hr0, false_or,
      hri] at hr
    cases hs' : s.testBit i <;> cases ht' : t.testBit i <;> simp_all
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : b ≤ i)
    rw [Nat.testBit_eq_false_of_lt (hs.trans_le hp), Nat.testBit_eq_false_of_lt (ht.trans_le hp)]

/-- Exact time of the last singleton entry, including the one-coordinate box. -/
theorem entering_last (b : ℕ) : entering b (2 ^ b - 1) = {0} := by
  ext r
  by_cases hr : r = 0
  · subst r
    simp [entering]
  · have hr0 : r.val ≠ 0 := by simpa using hr
    have hi : b - r.val < b := by omega
    have hb := Nat.testBit_two_pow_sub_succ (x := 0) (Nat.two_pow_pos b) (b - r.val)
    simp only [Nat.zero_add, Nat.zero_testBit, Bool.not_false, Bool.and_true, hi, decide_true] at hb
    simp only [entering, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, hr0, hb, hr, Bool.true_eq_false, or_self]

/-- The terminal pair support enters at the printed explicit time. -/
theorem entering_terminal_pair {b : ℕ} (j : Fin (b + 1)) (hj : j ≠ 0) :
    entering b (2 ^ b - 1 - 2 ^ (b - j.val)) = {0, j} := by
  have hj0 : j.val ≠ 0 := by simpa using hj
  have hp : 2 ^ (b - j.val) < 2 ^ b := by
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have ht : 2 ^ b - 1 - 2 ^ (b - j.val) = 2 ^ b - (2 ^ (b - j.val) + 1) := by omega
  ext r
  by_cases hr : r = 0
  · subst r
    simp [entering]
  · have hr0 : r.val ≠ 0 := by simpa using hr
    have hi : b - r.val < b := by omega
    have hb := Nat.testBit_two_pow_sub_succ hp (b - r.val)
    by_cases hrj : r = j
    · subst r
      simp [entering, ht, hb]
    · have hne : b - r.val ≠ b - j.val := by
        intro heq
        exact hrj (Fin.ext (by omega))
      simp [entering, ht, hb, Nat.testBit_two_pow_of_ne hne.symm, hi, hr, hrj]

theorem terminal_entry_times_unique {b t : ℕ} (ht : t < 2 ^ b) :
    (entering b t = {0} ↔ t = 2 ^ b - 1) ∧
    (∀ j : Fin (b + 1), j ≠ 0 →
      (entering b t = {0, j} ↔ t = 2 ^ b - 1 - 2 ^ (b - j.val))) := by
  have hlast : 2 ^ b - 1 < 2 ^ b := by have := Nat.two_pow_pos b; omega
  constructor
  · constructor
    · intro h
      exact entering_injective ht hlast (h.trans (entering_last b).symm)
    · rintro rfl
      exact entering_last b
  · intro j hj
    constructor
    · intro h
      exact entering_injective ht (lt_of_le_of_lt (Nat.sub_le _ _) hlast)
        (h.trans (entering_terminal_pair j hj).symm)
    · rintro rfl
      exact entering_terminal_pair j hj

/-- The schedule applies to arbitrary legal vertex listings and deletion choices. -/
theorem counter_major_schedule {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {C' : Set (EuclideanSpace ℝ (Fin (b + 1)))} {y' : EuclideanSpace ℝ (Fin (b + 1))} {n : ℕ}
    (run : WolfeMajorCycle (boxOracle c b) (corralSet c b m) (closedPoint c b m) C' y' n) :
    (growthTime m ∧ n = 1 ∧ C' = insert (vertex (widths c b) (entering b m)) (corralSet c b m)) ∨
    (¬growthTime m ∧ n = 2 ∧ ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b m},
      ν.val ∈ zeroBits b m ∧ (∀ r ∈ zeroBits b m, r ≤ ν.val) ∧
      C' = insert (vertex (widths c b) (entering b m))
        (corralSet c b m \ {vertex (widths c b) (corralSupport b m ν.val)})) := by
  obtain ⟨B, u, hrun, hC, _⟩ := counter_major_reindexed hc hm run
  rcases counter_minor_schedule hc hm hrun with ⟨hg, hB, hn⟩ | ⟨hg, ν, hν, hmax, hB, hn⟩
  · refine Or.inl ⟨hg, hn, ?_⟩
    rw [← hC, hB, maintainedSet_univ, enlarged_range c hm]
  · refine Or.inr ⟨hg, hn, ν, hν, hmax, ?_⟩
    rw [← hC, hB, survivorSet hc hm ν hν hmax]
    exact corralSet_increment_replace hc hm hν hmax ν.property

/-- Exact corral growth: its size increases by one at exceptional times
and is unchanged at every other cycle. -/
theorem corralSet_card_increment {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (corralSet c b (m + 1)).ncard = (corralSet c b m).ncard + if growthTime m then 1 else 0 := by
  obtain ⟨B, u, n, hrun, _, _, hC, _⟩ := (counter_minor_cycle hc hm).1
  have hcard : (corralSet c b (m + 1)).ncard = B.card := by
    rw [← hC, maintainedSet,
      Set.ncard_image_of_injective _ (enlarged_affineIndependent hc hm).injective,
      Set.ncard_coe_finset]
  rw [hcard, corralSet_ncard_nonterminal (by linarith) hm]
  rcases counter_minor_schedule hc hm hrun with ⟨hg, hB, _⟩ | ⟨hg, ν, _, _, hB, _⟩
  · rw [if_pos hg, hB]
    simp [CycleIndex, Fintype.card_option, corralIndices_card]
  · rw [if_neg hg, hB, Finset.card_sdiff]
    simp [Fintype.card_option, corralIndices_card]

end
end SPLP.Counter
