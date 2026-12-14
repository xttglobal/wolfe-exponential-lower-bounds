/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowQuietLowerStep

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Locate the first eligible top call using only lower driving words.
The state is returned before that call's top coin is read. Growth or tape
exhaustion without an eligible call returns none. -/
def eligibleLower {n : ℕ} : Rows (Fin (n + 1)) → List (Fin n → Bool) → Option (ℕ × Rows (Fin (n + 1)))
  | _, [] => none
  | F, τ :: tape =>
      if F.gamma (Fin.last n) ≤ 0 then some (0, F)
      else if fixedSupport F.dropLast τ = ∅ then none
      else (eligibleLower (quietAdvance F τ) tape).map (fun p => (p.1 + 1, p.2))

theorem eligibleLower_here {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin n → Bool)
    (tape : List (Fin n → Bool)) (he : F.gamma (Fin.last n) ≤ 0) :
    eligibleLower F (τ :: tape) = some (0, F) := by rw [eligibleLower, if_pos he]

theorem eligibleLower_next {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin n → Bool)
    (tape : List (Fin n → Bool)) (hp : 0 < F.gamma (Fin.last n))
    (he : fixedSupport F.dropLast τ ≠ ∅) :
    eligibleLower F (τ :: tape) = (eligibleLower (quietAdvance F τ) tape).map (fun p => (p.1 + 1, p.2)) := by
  rw [eligibleLower, if_neg (not_le_of_gt hp), if_neg he]

theorem eligibleLower_spec {n : ℕ} (F : Rows (Fin (n + 1))) (tape : List (Fin n → Bool))
    (k : ℕ) (H : Rows (Fin (n + 1))) (h : eligibleLower F tape = some (k, H)) :
    k < tape.length ∧ H.gamma (Fin.last n) ≤ 0 := by
  induction tape generalizing F k H with
  | nil => simp [eligibleLower] at h
  | cons τ tape ih =>
    by_cases hp : F.gamma (Fin.last n) ≤ 0
    · rw [eligibleLower_here F τ tape hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp, hp⟩
    · by_cases he : fixedSupport F.dropLast τ = ∅
      · rw [eligibleLower, if_neg hp, if_pos he] at h
        cases h
      · rw [eligibleLower_next F τ tape (lt_of_not_ge hp) he] at h
        obtain ⟨⟨j, G⟩, ht, hh⟩ := Option.map_eq_some_iff.mp h
        cases hh
        obtain ⟨hb, hg⟩ := ih _ _ _ ht
        exact ⟨Nat.add_lt_add_right hb 1, hg⟩

/-- The returned state is the actual unfinished block-prefix state, for
arbitrary first candidate words. No quiet-model state is substituted. -/
theorem eligibleLower_actual_prefix {n : ℕ} (F : Rows (Fin (n + 1)))
    (ws : List (BlockIndex n → Bool)) (k : ℕ) (H : Rows (Fin (n + 1)))
    (h : eligibleLower F (ws.map lowerWord) = some (k, H)) :
    (runBlocks lowerFirstBlock F (ws.take k)).terminal = H ∧
      (runBlocks lowerFirstBlock F (ws.take k)).finished = false := by
  induction ws generalizing F k H with
  | nil => simp [eligibleLower] at h
  | cons w ws ih =>
    rw [List.map_cons] at h
    by_cases hp : F.gamma (Fin.last n) ≤ 0
    · rw [eligibleLower_here F _ _ hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl⟩
    · have hpos := lt_of_not_ge hp
      by_cases he : fixedSupport F.dropLast (lowerWord w) = ∅
      · rw [eligibleLower, if_neg hp, if_pos he] at h
        cases h
      · rw [eligibleLower_next F _ _ hpos he] at h
        obtain ⟨⟨j, G⟩, ht, hh⟩ := Option.map_eq_some_iff.mp h
        cases hh
        have hi := ih (quietAdvance F (lowerWord w)) j G ht
        simpa only [List.take_succ_cons, runBlocks, Result.join, blockOutcome_unfinished F w he,
          Bool.false_eq_true, if_false, block_terminal_positive F w hpos] using hi

end
end SPLP.Window.Fresh
