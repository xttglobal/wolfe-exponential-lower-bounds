/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowEligibleMarked

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem eligibleTime_bound {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) :
    ((eligibleLower F (lowerDrivingTape w)).map Prod.fst).getD 0 < depth + 1 := by
  cases he : eligibleLower F (lowerDrivingTape w) with
  | none => simp
  | some p =>
    obtain ⟨k, H⟩ := p
    have hh := (eligibleLower_spec F (lowerDrivingTape w) k H he).1
    have hlen : (lowerDrivingTape w).length = depth + 1 := List.length_ofFn
    simpa only [Option.map_some, Option.getD_some, hlen] using hh

/-- The actual first eligible time when found; zero is an unused fallback
on the explicitly excluded no-eligible-call event. -/
def eligibleTime {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : Fin (depth + 1) :=
  ⟨((eligibleLower F (lowerDrivingTape w)).map Prod.fst).getD 0, eligibleTime_bound F w⟩

def eligibleEntry {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : Rows (Fin (n + 1)) :=
  ((eligibleLower F (lowerDrivingTape w)).map Prod.snd).getD F

def eligibleCoinIndex {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : BlockCoinIndex depth n :=
  (eligibleTime F w, false, Fin.last n)

theorem eligibleTime_first_flip {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) (t : Fin (depth + 1)) (j : Fin (n + 1)) :
    eligibleTime F (FiniteCoins.flipAt w (t, false, j)) = eligibleTime F w := by
  apply Fin.ext
  change ((eligibleLower F (lowerDrivingTape _)).map Prod.fst).getD 0 =
    ((eligibleLower F (lowerDrivingTape w)).map Prod.fst).getD 0
  rw [lowerDrivingTape_first_flip]

theorem eligibleCoinIndex_stable {depth n : ℕ} (F : Rows (Fin (n + 1))) :
    FiniteCoins.StableSelection (eligibleCoinIndex (depth := depth) F) := by
  intro w
  change (eligibleTime F (FiniteCoins.flipAt w (eligibleTime F w, false, Fin.last n)), false, Fin.last n) =
    (eligibleTime F w, false, Fin.last n)
  rw [eligibleTime_first_flip]

/-- The selected fresh top bit has its exact Bernoulli factor conditional
on any event of the entire lower driving tape. The entering state is fixed. -/
theorem eligible_coin_mass {depth n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1)))
    (P : List (Fin n → Bool) → Prop) :
    FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      (P (lowerDrivingTape w) ∧ eligibleLower F (lowerDrivingTape w) ≠ none) ∧
        w (eligibleCoinIndex F w) = true) =
      b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
        P (lowerDrivingTape w) ∧ eligibleLower F (lowerDrivingTape w) ≠ none) := by
  apply FiniteCoins.mass_exposed_bit b (eligibleCoinIndex F) (eligibleCoinIndex_stable F)
  intro w
  change (P (lowerDrivingTape (FiniteCoins.flipAt w (eligibleTime F w, false, Fin.last n))) ∧
    eligibleLower F (lowerDrivingTape (FiniteCoins.flipAt w (eligibleTime F w, false, Fin.last n))) ≠ none) ↔ _
  rw [lowerDrivingTape_first_flip]

theorem eligibleEntry_nonpos {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) (hf : eligibleLower F (lowerDrivingTape w) ≠ none) :
    (eligibleEntry F w).gamma (Fin.last n) ≤ 0 := by
  cases he : eligibleLower F (lowerDrivingTape w) with
  | none => exact (hf he).elim
  | some p =>
    obtain ⟨k, H⟩ := p
    simpa only [eligibleEntry, he, Option.map_some, Option.getD_some] using
      (eligibleLower_spec F (lowerDrivingTape w) k H he).2

theorem eligibleEntry_actual {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) (hf : eligibleLower F (lowerDrivingTape w) ≠ none) :
    (runBlocks lowerFirstBlock F ((blockWords w).take (eligibleTime F w).val)).terminal = eligibleEntry F w := by
  cases he : eligibleLower F (lowerDrivingTape w) with
  | none => exact (hf he).elim
  | some p =>
    obtain ⟨k, H⟩ := p
    have hmap : (blockWords w).map lowerWord = lowerDrivingTape w := map_blockWords_lowerDrivingTape w
    have hv : eligibleLower F ((blockWords w).map lowerWord) = some (k, H) := by rwa [hmap]
    simpa only [eligibleTime, eligibleEntry, he, Option.map_some, Option.getD_some] using
      (eligibleLower_actual_prefix F (blockWords w) k H hv).1

/-- A top update at the selected actual block, measured from the literal
upper prefix state and that block's actual candidate word. -/
def eligibleUpdate {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  eligibleLower F (lowerDrivingTape w) ≠ none ∧
    TopSelected (runBlocks lowerFirstBlock F ((blockWords w).take (eligibleTime F w).val)).terminal
      (fun p => w (eligibleTime F w, p))

theorem eligibleUpdate_of_coin {depth n : ℕ} (F : Rows (Fin (n + 1)))
    (w : BlockCoinIndex depth n → Bool) (hf : eligibleLower F (lowerDrivingTape w) ≠ none)
    (hc : w (eligibleCoinIndex F w) = true) : eligibleUpdate F w := by
  refine ⟨hf, ?_⟩
  rw [eligibleEntry_actual F w hf]
  exact top_enters_of_eligible_counting (eligibleEntry F w) _ (eligibleEntry_nonpos F w hf) hc

/-- A forced negative gamma may add successes. On every lower-tape event,
the actual selected update therefore has conditional success at least b. -/
theorem eligible_update_mass_ge {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 1))) (P : List (Fin n → Bool) → Prop) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool =>
      P (lowerDrivingTape w) ∧ eligibleLower F (lowerDrivingTape w) ≠ none) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  rw [← eligible_coin_mass b F P]
  apply FiniteCoins.mass_mono hb hb1
  intro w hw
  exact ⟨hw.1.1, eligibleUpdate_of_coin F w hw.1.2 hw.2⟩

end
end SPLP.Window.Fresh
