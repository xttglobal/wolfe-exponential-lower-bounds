/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCoinTape
import SPLP.WindowExposurePath

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

/-- Does the first pivot at or below r equal r? Growth without such a
pivot returns false. This is read from the literal ordered pivot record. -/
def firstCountsAt {n : ℕ} (r : Fin n) : List (Fin n) → Bool
  | [] => false
  | ν :: ps => if ν ≤ r then decide (ν = r) else firstCountsAt r ps

/-- Read the actual coin at the first call with no entering coordinate
above r. None means that the supplied tape ended before that call. -/
def firstEffectiveCoin {n : ℕ} (r : Fin n) : Rows (Fin n) → List (Fin n → Bool) → Option Bool
  | _, [] => none
  | F, τ :: rest =>
      if he : fixedSupport F τ = ∅ then some (τ r)
      else if pivot F τ he ≤ r then some (τ r)
      else firstEffectiveCoin r (advance F τ he) rest

theorem pivot_eq_iff_coin {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (r : Fin n)
    (hz : F.gamma r = 0) (he : fixedSupport F τ ≠ ∅) (hle : pivot F τ he ≤ r) :
    pivot F τ he = r ↔ τ r = true := by
  constructor
  · intro hp
    have hm := pivot_mem F τ he
    rw [hp] at hm
    simpa [hz] using hm
  · intro hc
    have hm : r ∈ fixedSupport F τ := by simp [hz, hc]
    exact le_antisymm hle (pivot_max F τ he r hm)

/-- Fidelity to the actual sampled coin, not merely a combinatorial
definition of a counting statistic. Higher replacements preserve zero gamma. -/
theorem firstCountsAt_iff_coin {n : ℕ} (F : Rows (Fin n)) (tape : List (Fin n → Bool))
    (r : Fin n) (hz : F.gamma r = 0) :
    firstCountsAt r (runTape F tape).pivots = true ↔ firstEffectiveCoin r F tape = some true := by
  induction tape generalizing F with
  | nil => simp [runTape, firstCountsAt, firstEffectiveCoin]
  | cons τ rest ih =>
    by_cases he : fixedSupport F τ = ∅
    · have hc : τ r ≠ true := by
        intro hc
        have hm : r ∈ fixedSupport F τ := by simp [hz, hc]
        simpa [he] using hm
      simp [runTape, firstCountsAt, firstEffectiveCoin, he, hc]
    · by_cases hle : pivot F τ he ≤ r
      · simp only [runTape, dif_neg he, firstCountsAt, firstEffectiveCoin, if_pos hle,
          decide_eq_true_eq, Option.some.injEq]
        exact pivot_eq_iff_coin F τ r hz he hle
      · have hz' : (advance F τ he).gamma r = 0 := by
          rw [advance, gamma_replace_below F _ _ _ _ r (lt_of_not_ge hle), hz]
        simpa only [runTape, dif_neg he, firstCountsAt, firstEffectiveCoin, if_neg hle] using ih _ hz'

theorem firstCountsAt_natural {n : ℕ} (F : Rows (Fin n)) (hF : NaturalGamma F)
    (tape : List (Fin n → Bool)) (r : Fin n) (hr : r.val ≠ 0) :
    firstCountsAt r (runTape F tape).pivots = true ↔ firstEffectiveCoin r F tape = some true :=
  firstCountsAt_iff_coin F tape r (by rw [hF r, if_neg hr])

/-- Every completed phase exposes the first effective coin at each
coordinate; tape exhaustion cannot be mistaken for a noncounting coin. -/
theorem firstEffectiveCoin_exists {n : ℕ} (F : Rows (Fin n)) (tape : List (Fin n → Bool))
    (r : Fin n) (h : (runTape F tape).finished = true) :
    ∃ v, firstEffectiveCoin r F tape = some v := by
  induction tape generalizing F with
  | nil => simp [runTape] at h
  | cons τ rest ih =>
    by_cases he : fixedSupport F τ = ∅
    · exact ⟨τ r, by simp [firstEffectiveCoin, he]⟩
    · by_cases hle : pivot F τ he ≤ r
      · exact ⟨τ r, by simp [firstEffectiveCoin, he, hle]⟩
      · have hh : (runTape (advance F τ he) rest).finished = true := by
          simpa only [runTape, dif_neg he] using h
        simpa only [firstEffectiveCoin, dif_neg he, if_neg hle] using ih _ hh

/-- Number of counting first-effective coins above coordinate zero. -/
def firstCount {n : ℕ} (ps : List (Fin n)) : ℕ :=
  ∑ r : Fin n, if r.val ≠ 0 ∧ firstCountsAt r ps = true then 1 else 0

theorem firstCount_natural {n : ℕ} (F : Rows (Fin n)) (hF : NaturalGamma F)
    (tape : List (Fin n → Bool)) :
    firstCount (runTape F tape).pivots =
      ∑ r : Fin n, if r.val ≠ 0 ∧ firstEffectiveCoin r F tape = some true then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val = 0
  · simp [hr]
  · simp only [hr, not_false_eq_true, true_and, firstCountsAt_natural F hF tape r hr]

end
end SPLP.Window.Fresh
