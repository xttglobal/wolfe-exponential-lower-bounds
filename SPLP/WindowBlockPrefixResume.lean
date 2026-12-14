/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTrialSelection

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem runBlocks_append {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (F : Rows (Fin (n + 1))) (xs ys : List (BlockIndex n → Bool)) :
    runBlocks kernel F (xs ++ ys) =
      (runBlocks kernel F xs).join (runBlocks kernel (runBlocks kernel F xs).terminal ys) := by
  induction xs generalizing F with
  | nil => simp only [List.nil_append, runBlocks, Result.join, Bool.false_eq_true, if_false, List.nil_append]
  | cons w xs ih =>
    simp only [List.cons_append, runBlocks, ih]
    rw [← Result.join_assoc]
    cases ha : (blockOutcome (kernel F w)).finished <;> simp [Result.join, ha]

theorem FirstLowerVisit.postfix {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre)
    (hl : fixedSupport H.dropLast (lowerWord w) ≠ ∅) :
    (runBlocks lowerFirstBlock F (pre ++ [w])).terminal = blockAdvance H w hl ∧
      (runBlocks lowerFirstBlock F (pre ++ [w])).finished = false := by
  rw [runBlocks_append]
  simp only [Result.join, h.prefix.2, Bool.false_eq_true, if_false, h.prefix.1,
    runBlocks, blockOutcome_unfinished H w hl, blockAdvance_terminal H w hl]
  simp

theorem FirstLowerVisit.suffix_finished {n : ℕ} {r : Fin n}
    {F H : Rows (Fin (n + 1))} {ws pre rest : List (BlockIndex n → Bool)}
    {w : BlockIndex n → Bool} (h : FirstLowerVisit r F ws H w rest pre)
    (hl : fixedSupport H.dropLast (lowerWord w) ≠ ∅)
    (hf : (runTape F.dropLast (ws.map lowerWord)).finished = true) :
    (runTape (blockAdvance H w hl).dropLast (rest.map lowerWord)).finished = true := by
  rw [h.decomposition, List.map_append, List.map_cons, runTape_append] at hf
  simp only [Result.join, h.lower_prefix.2, Bool.false_eq_true, if_false, h.lower_prefix.1,
    runTape, dif_neg hl] at hf
  rwa [blockAdvance_dropLast]

theorem trialSelectedState_actual {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool)
    (hu : (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).finished = false)
    (hs : trialSearch F r w ≠ none) :
    (runBlocks lowerFirstBlock F ((blockWords w).take (trialTime F r w).val)).terminal = trialSelectedState F r w := by
  cases he : trialSearch F r w with
  | none => exact (hs he).elim
  | some p =>
    obtain ⟨k, H⟩ := p
    have hmap : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
    have hv : eligibleLower (trialEntry F r w) (((blockWords w).drop (trialCut F r w)).map lowerWord) = some (k, H) := by
      rw [List.map_drop, hmap]
      exact he
    have hh := (eligibleLower_actual_prefix (trialEntry F r w) _ k H hv).1
    change (runBlocks lowerFirstBlock F ((blockWords w).take (trialTimeVal F r w))).terminal = _
    rw [trialTimeVal, he, List.take_add, runBlocks_append,
      Result.join_terminal_of_unfinished _ _ hu]
    simpa only [trialEntry, trialSelectedState, he, Option.map_some, Option.getD_some] using hh

def actualTrialUpdate {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  trialSearch F r w ≠ none ∧
    TopSelected (runBlocks lowerFirstBlock F ((blockWords w).take (trialTime F r w).val)).terminal
      (fun p => w (trialTime F r w, p))

theorem trialUpdate_actual {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool)
    (hu : (runBlocks lowerFirstBlock F ((blockWords w).take (trialCut F r w))).finished = false)
    (h : trialUpdate F r w) : actualTrialUpdate F r w := by
  refine ⟨h.1, ?_⟩
  rw [trialSelectedState_actual F r w hu h.1]
  exact h.2

end
end SPLP.Window.Fresh
