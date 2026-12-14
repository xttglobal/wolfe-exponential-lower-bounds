/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMarkedEligibleExposure

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- The first eligible call occurs no later than the first lower call
with pivot at or below the stored marked coordinate (including growth).
Thus the search stays inside the charged record-pivot interval. -/
theorem eligibleLower_before_effective {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (tape : List (Fin n → Bool)) (k : ℕ) (H : Rows (Fin (n + 1)))
    (hm : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc)
    (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc) (h : eligibleLower F tape = some (k, H)) :
    k < lowerEffectiveLength r F.dropLast tape := by
  induction tape generalizing F k H with
  | nil => simp [eligibleLower] at h
  | cons τ tape ih =>
    by_cases hp : F.gamma (Fin.last n) ≤ 0
    · rw [eligibleLower_here F τ tape hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold lowerEffectiveLength
      split_ifs <;> omega
    · have hpos := lt_of_not_ge hp
      obtain ⟨he, hhigh⟩ := positive_top_higher F r τ hpos hm hr hb
      have path := quietAdvance_above r F τ he hhigh
      have hm' : r.castSucc ∈ (quietAdvance F τ).row (Fin.last n) := by
        rwa [quietAdvance_top_row F τ hpos he]
      have hr' : 1 ≤ (quietAdvance F τ).gamma r.castSucc := by
        rwa [path.gamma_le r.castSucc le_rfl]
      have hb' : ∀ j < r, 0 ≤ (quietAdvance F τ).gamma j.castSucc := by
        intro j hj
        rw [path.gamma_le j.castSucc (show j.castSucc ≤ r.castSucc from hj.le)]
        exact hb j hj
      rw [eligibleLower_next F τ tape hpos he] at h
      obtain ⟨⟨j, G⟩, ht, hh⟩ := Option.map_eq_some_iff.mp h
      cases hh
      have hi := ih _ j G hm' hr' hb' ht
      rw [quietAdvance_dropLast F τ he] at hi
      rw [lowerEffectiveLength_higher r F.dropLast τ tape he hhigh]
      exact Nat.add_lt_add_right hi 1

theorem eligibleTime_le_firstLowerIndex {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool)
    (hm : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc)
    (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc)
    (hf : eligibleLower F (lowerDrivingTape w) ≠ none) :
    (eligibleTime F w).val ≤ (firstLowerIndex F r w).val := by
  cases he : eligibleLower F (lowerDrivingTape w) with
  | none => exact (hf he).elim
  | some p =>
    obtain ⟨k, H⟩ := p
    have hi := eligibleLower_before_effective F r (lowerDrivingTape w) k H hm hr hb he
    change ((eligibleLower F (lowerDrivingTape w)).map Prod.fst).getD 0 ≤
      lowerEffectiveLength r F.dropLast (lowerDrivingTape w) - 1
    simp only [he, Option.map_some, Option.getD_some]
    omega

end
end SPLP.Window.Fresh
