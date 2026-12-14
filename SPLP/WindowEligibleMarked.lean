/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowEligibleLowerSearch

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- If a marked entry of size at least one is stored in the top row,
a positive top gamma forces a higher lower pivot on every lower call. -/
theorem positive_top_higher {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (τ : Fin n → Bool) (hp : 0 < F.gamma (Fin.last n))
    (hm : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc)
    (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc) :
    ∃ he : fixedSupport F.dropLast τ ≠ ∅, r < pivot F.dropLast τ he := by
  have hex : ∃ j ∈ fixedSupport F.dropLast τ, r < j := by
    by_contra hn
    have hw : ∀ j ∈ fixedSupport F.dropLast τ, j < r := by
      intro j hj
      have hle : j ≤ r := le_of_not_gt (fun hgt => hn ⟨j, hj, hgt⟩)
      have hne : j ≠ r := by
        intro heq
        subst j
        have ha := (fixedSupport_admissible F.dropLast τ).1 r hj
        rw [gamma_dropLast] at ha
        linarith
      exact lt_of_le_of_ne hle hne
    have hnonneg := nonnegative_before_descent F.dropLast r _ (fixedSupport_admissible _ τ) hw
      (fun j hj => by simpa only [gamma_dropLast] using hb j hj)
    have ht := top_eligible_of_marked F r (fun j => by simpa only [gamma_dropLast] using hnonneg j) hm hr
    exact (not_le_of_gt hp) ht
  obtain ⟨j, hj, hrj⟩ := hex
  have he := Finset.ne_empty_of_mem hj
  exact ⟨he, hrj.trans_le (pivot_max _ _ he j hj)⟩

/-- On a completed lower phase, a stored marked coordinate guarantees
an actual eligible call before any lower descent can end its interval. -/
theorem eligibleLower_exists_marked {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (tape : List (Fin n → Bool))
    (hm : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc)
    (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc)
    (hf : (runTape F.dropLast tape).finished = true) :
    ∃ k H, eligibleLower F tape = some (k, H) := by
  induction tape generalizing F with
  | nil => simp only [runTape, Bool.false_eq_true] at hf
  | cons τ tape ih =>
    by_cases hp : F.gamma (Fin.last n) ≤ 0
    · exact ⟨0, F, eligibleLower_here F τ tape hp⟩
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
      have hf' : (runTape (quietAdvance F τ).dropLast tape).finished = true := by
        rw [quietAdvance_dropLast F τ he]
        simpa only [runTape, dif_neg he] using hf
      obtain ⟨k, H, ht⟩ := ih _ hm' hr' hb' hf'
      exact ⟨k + 1, H, by rw [eligibleLower_next F τ tape hpos he, ht]; rfl⟩

/-- The same deterministic guarantee covers an unchanged initial top
row through its bottom entry; no hidden marked coin is needed in this case. -/
theorem eligibleLower_exists_bottom {n : ℕ} (F : Rows (Fin (n + 2)))
    (tape : List (Fin (n + 1) → Bool)) (hm : (0 : Fin (n + 2)) ∈ F.row (Fin.last (n + 1)))
    (hf : (runTape F.dropLast tape).finished = true) :
    ∃ k H, eligibleLower F tape = some (k, H) := by
  apply eligibleLower_exists_marked F 0 tape hm ?_ ?_ hf
  · have hg := gamma_at_zero F (0 : Fin (n + 2)) rfl
    change 1 ≤ F.gamma 0
    rw [hg]
  · intro j hj
    simp at hj

end
end SPLP.Window.Fresh
