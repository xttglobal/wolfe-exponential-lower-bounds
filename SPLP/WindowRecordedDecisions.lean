/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCountingTrialMass

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Every recorded decision is at the literal unfinished block prefix.
The erased marked row bit is unnecessary for reading the top decision. -/
theorem deferredScan_index {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (i : ℕ)
    (hi : i < (deferredScan r F ws).history.length) :
    (runBlocks lowerFirstBlock F (ws.take i)).finished = false ∧
      ∃ hw : i < ws.length, (deferredScan r F ws).history[i] =
        observeRefresh r (runBlocks lowerFirstBlock F (ws.take i)).terminal ws[i] := by
  induction ws generalizing F i with
  | nil => simp [deferredScan] at hi
  | cons w ws ih =>
    by_cases hl : fixedSupport F.dropLast (lowerWord w) = ∅
    · have he : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r := by simp [hl]
      simp only [deferredScan_effective r F w ws he] at hi ⊢
      have hz : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, Nat.zero_lt_succ _, rfl⟩
    · by_cases hr : pivot F.dropLast (lowerWord w) hl ≤ r
      · have he : ∀ j ∈ fixedSupport F.dropLast (lowerWord w), j ≤ r :=
          fun j hj => (pivot_max _ _ hl j hj).trans hr
        simp only [deferredScan_effective r F w ws he] at hi ⊢
        have hz : i = 0 := by simpa using hi
        subst i
        exact ⟨rfl, Nat.zero_lt_succ _, rfl⟩
      · simp only [deferredScan_higher r F w ws hl (lt_of_not_ge hr)] at hi ⊢
        cases i with
        | zero => exact ⟨rfl, Nat.zero_lt_succ _, rfl⟩
        | succ i =>
          have ht : i < (deferredScan r (blockAdvance F w hl) ws).history.length :=
            Nat.lt_of_succ_lt_succ hi
          obtain ⟨hu, hw, ho⟩ := ih (blockAdvance F w hl) i ht
          refine ⟨?_, Nat.succ_lt_succ hw, ?_⟩
          · simpa only [List.take_succ_cons, runBlocks, Result.join,
              blockOutcome_unfinished F w hl, Bool.false_eq_true, if_false,
              blockAdvance_terminal F w hl] using hu
          · simpa only [List.getElem_cons_succ, List.take_succ_cons, runBlocks, Result.join,
              blockOutcome_unfinished F w hl, Bool.false_eq_true, if_false,
              blockAdvance_terminal F w hl] using ho

theorem deferredScan_decision {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (i : ℕ)
    (hi : i < (deferredScan r F ws).history.length) (hw : i < ws.length) :
    (deferredScan r F ws).history[i].2.2 = true ↔
      TopSelected (runBlocks lowerFirstBlock F (ws.take i)).terminal ws[i] := by
  obtain ⟨_, _, ho⟩ := deferredScan_index r F ws i hi
  rw [ho]
  simp only [observeRefresh, decide_eq_true_eq]

/-- A decision flag in a half-open interval of the recorded history. -/
def recordedIntervalUpdate {n : ℕ} (history : List (RevealedRefresh n)) (a e : ℕ) : Prop :=
  ∃ i, a ≤ i ∧ i < e ∧ ∃ hi : i < history.length, history[i].2.2 = true

/-- A real top update in a half-open interval of the block execution.
The unfinished-prefix condition explicitly excludes events after growth. -/
def executedIntervalUpdate {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (a e : ℕ) : Prop :=
  ∃ i, a ≤ i ∧ i < e ∧ (runBlocks lowerFirstBlock F (ws.take i)).finished = false ∧
    ∃ hi : i < ws.length, TopSelected (runBlocks lowerFirstBlock F (ws.take i)).terminal ws[i]

/-- Any already resolved interval is completely measurable from the
erased scan. This is an equivalence of concrete events, not a measurability assumption. -/
theorem recordedIntervalUpdate_iff {n : ℕ} (r : Fin n) (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (a e : ℕ)
    (he : e ≤ (deferredScan r F ws).history.length) :
    recordedIntervalUpdate (deferredScan r F ws).history a e ↔
      executedIntervalUpdate F ws a e := by
  constructor
  · rintro ⟨i, ha, hi, hs, hd⟩
    obtain ⟨hu, hw, _⟩ := deferredScan_index r F ws i hs
    exact ⟨i, ha, hi, hu, hw, (deferredScan_decision r F ws i hs hw).mp hd⟩
  · rintro ⟨i, ha, hi, _, hw, hd⟩
    have hs := hi.trans_le he
    exact ⟨i, ha, hi, hs, (deferredScan_decision r F ws i hs hw).mpr hd⟩

end
end SPLP.Window.Fresh
