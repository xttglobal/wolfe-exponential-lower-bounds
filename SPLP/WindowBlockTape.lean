/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTapeComposition

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def runBlocks {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n) :
    Rows (Fin (n + 1)) → List (BlockIndex n → Bool) → Result (n + 1)
  | F, [] => ⟨F, [], false⟩
  | F, w :: ws =>
      let out := blockOutcome (kernel F w)
      out.join (runBlocks kernel out.terminal ws)

/-- A state-dependent flattening, padded after completion. Padding is
harmless because the literal interpreter stops at the first growth call. -/
def flattenBlocks {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (words : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → List (Fin (n + 1) → Bool)) :
    Rows (Fin (n + 1)) → List (BlockIndex n → Bool) → List (Fin (n + 1) → Bool)
  | _, [] => []
  | F, w :: ws => words F w ++ flattenBlocks kernel words (blockOutcome (kernel F w)).terminal ws

theorem runBlocks_eq_runTape {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (words : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → List (Fin (n + 1) → Bool))
    (h : ∀ F w, runTape F (words F w) = blockOutcome (kernel F w))
    (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    runBlocks kernel F ws = runTape F (flattenBlocks kernel words F ws) := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    simp only [runBlocks, flattenBlocks, runTape_append, h, ih]

theorem flattenBlocks_length_ge {n : ℕ}
    (kernel : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → BlockView n)
    (words : Rows (Fin (n + 1)) → (BlockIndex n → Bool) → List (Fin (n + 1) → Bool))
    (h : ∀ F w, 1 ≤ (words F w).length)
    (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    ws.length ≤ (flattenBlocks kernel words F ws).length := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    have hi := ih (blockOutcome (kernel F w)).terminal
    have hh := h F w
    simp only [flattenBlocks, List.length_append, List.length_cons]
    omega

theorem blockTape_length_pos {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    1 ≤ (blockTape F w).length := by
  unfold blockTape
  split_ifs <;> simp

theorem lowerFirstBlock_execution {n : ℕ} (F : Rows (Fin (n + 1))) (w : BlockIndex n → Bool) :
    runTape F (blockTape F (reorderBlock F w)) = blockOutcome (lowerFirstBlock F w) := by
  rw [serialBlock_execution, serialBlock_reorder]

theorem serialBlocks_execution {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    runBlocks serialBlock F ws = runTape F (flattenBlocks serialBlock blockTape F ws) :=
  runBlocks_eq_runTape _ _ serialBlock_execution F ws

theorem lowerFirstBlocks_execution {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool)) :
    runBlocks lowerFirstBlock F ws =
      runTape F (flattenBlocks lowerFirstBlock (fun G w => blockTape G (reorderBlock G w)) F ws) :=
  runBlocks_eq_runTape _ _ lowerFirstBlock_execution F ws

theorem serialBlocks_finished {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool))
    (hcap : 2 ^ n ≤ ws.length) : (runBlocks serialBlock F ws).finished = true := by
  rw [serialBlocks_execution]
  exact runTape_finishes F _ (hcap.trans (flattenBlocks_length_ge _ _ blockTape_length_pos F ws))

theorem lowerFirstBlocks_finished {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool))
    (hcap : 2 ^ n ≤ ws.length) : (runBlocks lowerFirstBlock F ws).finished = true := by
  rw [lowerFirstBlocks_execution]
  exact runTape_finishes F _ (hcap.trans (flattenBlocks_length_ge _ _
    (fun G w => blockTape_length_pos G (reorderBlock G w)) F ws))

theorem lowerFirstBlocks_phase {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool))
    (hcap : 2 ^ n ≤ ws.length) :
    Phase F (runBlocks lowerFirstBlock F ws).terminal ((runBlocks lowerFirstBlock F ws).pivots.length + 1) := by
  have hh := lowerFirstBlocks_finished F ws hcap
  rw [lowerFirstBlocks_execution] at hh ⊢
  exact ((runTape_spec F _).1 hh).toPhase

theorem lowerFirstBlocks_duration_bound {n : ℕ} (F : Rows (Fin (n + 1))) (ws : List (BlockIndex n → Bool))
    (hcap : 2 ^ n ≤ ws.length) :
    1 ≤ (runBlocks lowerFirstBlock F ws).pivots.length + 1 ∧
      (runBlocks lowerFirstBlock F ws).pivots.length + 1 ≤ 2 ^ n :=
  ⟨by omega, (lowerFirstBlocks_phase F ws hcap).length_le⟩

end
end SPLP.Window.Fresh
