/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCountedTrialEntry

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem positive_top_higher_with_mark {n : ℕ} (F : Rows (Fin (n + 1))) (r m : Fin n)
    (τ : Fin n → Bool) (hp : 0 < F.gamma (Fin.last n))
    (hm : m.castSucc ∈ F.row (Fin.last n)) (hg : 1 ≤ F.gamma m.castSucc)
    (hr : 1 ≤ F.gamma r.castSucc) (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc) :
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
    exact (not_le_of_gt hp) (top_eligible_of_marked F m
      (fun j => by simpa only [gamma_dropLast] using hnonneg j) hm hg)
  obtain ⟨j, hj, hrj⟩ := hex
  have he := Finset.ne_empty_of_mem hj
  exact ⟨he, hrj.trans_le (pivot_max _ _ he j hj)⟩

/-- A stored mark anywhere in the preserved prefix suffices for the
same before-descent bound. In particular this covers the original bottom. -/
theorem eligibleLower_before_effective_with_mark {n : ℕ} (F : Rows (Fin (n + 1)))
    (r m : Fin n) (hmr : m ≤ r) (tape : List (Fin n → Bool)) (k : ℕ) (H : Rows (Fin (n + 1)))
    (hm : m.castSucc ∈ F.row (Fin.last n)) (hg : 1 ≤ F.gamma m.castSucc)
    (hr : 1 ≤ F.gamma r.castSucc) (hb : ∀ j < r, 0 ≤ F.gamma j.castSucc)
    (h : eligibleLower F tape = some (k, H)) : k < lowerEffectiveLength r F.dropLast tape := by
  induction tape generalizing F k H with
  | nil => simp [eligibleLower] at h
  | cons τ tape ih =>
    by_cases hp : F.gamma (Fin.last n) ≤ 0
    · rw [eligibleLower_here F τ tape hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold lowerEffectiveLength
      split_ifs <;> omega
    · have hpos := lt_of_not_ge hp
      obtain ⟨he, hhigh⟩ := positive_top_higher_with_mark F r m τ hpos hm hg hr hb
      have path := quietAdvance_above r F τ he hhigh
      have hm' : m.castSucc ∈ (quietAdvance F τ).row (Fin.last n) := by
        rwa [quietAdvance_top_row F τ hpos he]
      have hg' : 1 ≤ (quietAdvance F τ).gamma m.castSucc := by
        rwa [path.gamma_le m.castSucc (show m.castSucc ≤ r.castSucc from hmr)]
      have hr' : 1 ≤ (quietAdvance F τ).gamma r.castSucc := by
        rwa [path.gamma_le r.castSucc le_rfl]
      have hb' : ∀ j < r, 0 ≤ (quietAdvance F τ).gamma j.castSucc := by
        intro j hj
        rw [path.gamma_le j.castSucc (show j.castSucc ≤ r.castSucc from hj.le)]
        exact hb j hj
      rw [eligibleLower_next F τ tape hpos he] at h
      obtain ⟨⟨j, G⟩, ht, hh⟩ := Option.map_eq_some_iff.mp h
      cases hh
      have hi := ih _ j G hm' hg' hr' hb' ht
      rw [quietAdvance_dropLast F τ he] at hi
      rw [lowerEffectiveLength_higher r F.dropLast τ tape he hhigh]
      exact Nat.add_lt_add_right hi 1

def inTrialInterval {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Prop :=
  (trialTime F r w).val < trialCut F r w +
    lowerEffectiveLength r (trialEntry F r w).dropLast ((lowerDrivingTape w).drop (trialCut F r w))

/-- A counted success must be an actual update inside this trial's
assigned interval, rather than an arbitrary later eligible update. -/
def chargedTrialUpdate {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (w : BlockCoinIndex depth n → Bool) : Prop := actualTrialUpdate F r w ∧ inTrialInterval F r w

theorem trialTime_in_interval_marked {depth n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (w : BlockCoinIndex depth n → Bool)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true)
    (hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true)
    (hm : r.castSucc ∈ (deferredScan r F (blockWords w)).state.row (Fin.last n))
    (hs : trialSearch F r w ≠ none) : inTrialInterval F r w := by
  obtain ⟨_, hlarge, hbelow, hrow, _⟩ := trialEntry_counted_spec F r hF hr w hc hf
  have hm' : r.castSucc ∈ (trialEntry F r w).row (Fin.last n) := by rwa [hrow]
  cases he : trialSearch F r w with
  | none => exact (hs he).elim
  | some p =>
    have hi := eligibleLower_before_effective (trialEntry F r w) r _ p.1 p.2 hm' hlarge hbelow he
    change trialTimeVal F r w < _
    rw [trialTimeVal, he]
    exact Nat.add_lt_add_left hi (trialCut F r w)

theorem trialTime_in_interval_bottom {depth n : ℕ} (F : Rows (Fin (n + 2))) (r : Fin (n + 1))
    (hF : NaturalGamma F) (hr : r.val ≠ 0) (w : BlockCoinIndex depth (n + 1) → Bool)
    (hc : firstCountsAt r (runTape F.dropLast (lowerDrivingTape w)).pivots = true)
    (hf : (runTape F.dropLast (lowerDrivingTape w)).finished = true)
    (hm : (0 : Fin (n + 2)) ∈ (trialEntry F r w).row (Fin.last (n + 1)))
    (hs : trialSearch F r w ≠ none) : inTrialInterval F r w := by
  obtain ⟨_, hlarge, hbelow, _, _⟩ := trialEntry_counted_spec F r hF hr w hc hf
  have hg : 1 ≤ (trialEntry F r w).gamma (0 : Fin (n + 2)) := by
    rw [gamma_at_zero _ 0 rfl]
  cases he : trialSearch F r w with
  | none => exact (hs he).elim
  | some p =>
    have hi := eligibleLower_before_effective_with_mark (trialEntry F r w) r 0 (Fin.zero_le r)
      _ p.1 p.2 hm hg hlarge hbelow he
    change trialTimeVal F r w < _
    rw [trialTimeVal, he]
    exact Nat.add_lt_add_left hi (trialCut F r w)

end
end SPLP.Window.Fresh
