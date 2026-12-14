/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowEligibleCoinExposure

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem eligible_update_mass_on_found {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 1))) (P : List (Fin n → Bool) → Prop)
    (hf : ∀ w : BlockCoinIndex depth n → Bool, P (lowerDrivingTape w) →
      eligibleLower F (lowerDrivingTape w) ≠ none) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  have he := FiniteCoins.mass_congr b
    (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleLower F (lowerDrivingTape w) ≠ none)
    (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w))
    (fun w => ⟨And.left, fun hp => ⟨hp, hf w hp⟩⟩)
  have hh := eligible_update_mass_ge (depth := depth) hb hb1 F P
  rwa [he] at hh

theorem eligible_update_mass_of_found {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 1))) (P : List (Fin n → Bool) → Prop)
    (hf : ∀ w : BlockCoinIndex depth n → Bool, eligibleLower F (lowerDrivingTape w) ≠ none) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  have he := FiniteCoins.mass_congr b
    (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleLower F (lowerDrivingTape w) ≠ none)
    (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w))
    (fun w => and_iff_left (hf w))
  have hh := eligible_update_mass_ge (depth := depth) hb hb1 F P
  rwa [he] at hh

/-- For a fixed state after a counted lower pivot with its marked entry
stored in the top row, the first later eligible call is an actual update
with conditional probability at least b, given the complete future lower tape. -/
theorem marked_eligible_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (r : Fin (n + 1))
    (hm : r.castSucc ∈ F.row (Fin.last (n + 1))) (hr : 1 ≤ F.gamma r.castSucc)
    (hl : ∀ j < r, 0 ≤ F.gamma j.castSucc) (hcap : 2 ^ n ≤ depth + 1)
    (P : List (Fin (n + 1) → Bool) → Prop) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  apply eligible_update_mass_of_found hb hb1 F P
  intro w
  have hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true := by
    apply runTape_finishes
    simpa only [lowerDrivingTape, List.length_ofFn] using hcap
  obtain ⟨k, H, he⟩ := eligibleLower_exists_marked F r (lowerDrivingTape w) hm hr hl hf
  rw [he]
  exact Option.some_ne_none _

/-- The deterministic initial-bottom case has the stronger one-coin bound;
it does not pay a Bernoulli factor for stored marked membership. -/
theorem bottom_eligible_update_mass {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hm : (0 : Fin (n + 2)) ∈ F.row (Fin.last (n + 1)))
    (hcap : 2 ^ n ≤ depth + 1) (P : List (Fin (n + 1) → Bool) → Prop) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  apply eligible_update_mass_of_found hb hb1 F P
  intro w
  have hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true := by
    apply runTape_finishes
    simpa only [lowerDrivingTape, List.length_ofFn] using hcap
  obtain ⟨k, H, he⟩ := eligibleLower_exists_bottom F (lowerDrivingTape w) hm hf
  rw [he]
  exact Option.some_ne_none _

/-- The suffix version needed after an adaptive prefix: completion is
required only on the conditioning event, with no uniform remaining cap. -/
theorem marked_eligible_update_on_complete {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 1))) (r : Fin n)
    (hm : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc)
    (hl : ∀ j < r, 0 ≤ F.gamma j.castSucc) (P : List (Fin n → Bool) → Prop)
    (hcomplete : ∀ tape, P tape → (runTape F.dropLast tape).finished = true) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth n → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  apply eligible_update_mass_on_found hb hb1 F P
  intro w hp
  obtain ⟨k, H, he⟩ := eligibleLower_exists_marked F r (lowerDrivingTape w) hm hr hl (hcomplete _ hp)
  rw [he]
  exact Option.some_ne_none _

theorem bottom_eligible_update_on_complete {depth n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (F : Rows (Fin (n + 2))) (hm : (0 : Fin (n + 2)) ∈ F.row (Fin.last (n + 1)))
    (P : List (Fin (n + 1) → Bool) → Prop)
    (hcomplete : ∀ tape, P tape → (runTape F.dropLast tape).finished = true) :
    b * FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w)) ≤
      FiniteCoins.mass b (fun w : BlockCoinIndex depth (n + 1) → Bool => P (lowerDrivingTape w) ∧ eligibleUpdate F w) := by
  apply eligible_update_mass_on_found hb hb1 F P
  intro w hp
  obtain ⟨k, H, he⟩ := eligibleLower_exists_bottom F (lowerDrivingTape w) hm (hcomplete _ hp)
  rw [he]
  exact Option.some_ne_none _

end
end SPLP.Window.Fresh
