/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGammaUpdates

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {n : ℕ}

def UniqueRows (F : Rows (Fin n)) : Prop := ∀ i, F.gamma i ≠ 0

/-- The support update made by a unique call that does not grow the window. -/
def NegativeUpdate (F G : Rows (Fin n)) (ν : Fin n) : Prop :=
  ∃ (hν : ν ∈ negativeSupport F) (hmax : ∀ j ∈ negativeSupport F, j ≤ ν),
    G = F.replace (negativeSupport F) ν hν hmax

theorem NegativeUpdate.negative {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν) :
    F.gamma ν < 0 := by
  obtain ⟨hν, _, _⟩ := h
  simpa [negativeSupport] using hν

theorem NegativeUpdate.maximal {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν)
    (j : Fin n) (hj : F.gamma j < 0) : j ≤ ν := by
  obtain ⟨_, hm, _⟩ := h
  exact hm j (by simpa [negativeSupport] using hj)

theorem NegativeUpdate.below {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν)
    (j : Fin n) (hj : j < ν) : G.gamma j = F.gamma j := by
  obtain ⟨hν, hmax, rfl⟩ := h
  exact gamma_replace_below F _ ν hν hmax j hj

theorem NegativeUpdate.positive {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν) :
    0 < G.gamma ν := by
  obtain ⟨hν, hmax, rfl⟩ := h
  have hh := gamma_replace_ge_one F _ ν hν hmax (fun j hj =>
    (show F.gamma j < 0 by simpa [negativeSupport] using hj).le)
  linarith

theorem NegativeUpdate.row_at {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν) :
    G.row ν = negativeSupport F := by
  obtain ⟨_, _, rfl⟩ := h
  simp [Rows.replace]

theorem NegativeUpdate.row_other {F G : Rows (Fin n)} {ν : Fin n} (h : NegativeUpdate F G ν)
    (j : Fin n) (hj : j ≠ ν) : G.row j = F.row j := by
  obtain ⟨_, _, rfl⟩ := h
  simp [Rows.replace, hj]

/-- If the next update index decreases, the new negative support is exactly
the old negative support with the previous maximum removed. -/
theorem descent_support {F G J : Rows (Fin n)} {ν μ : Fin n}
    (hFG : NegativeUpdate F G ν) (hGJ : NegativeUpdate G J μ) (hμν : μ < ν) :
    negativeSupport G = (negativeSupport F).erase ν := by
  ext i
  by_cases hi : i < ν
  · simp only [negativeSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, hFG.below i hi]
    exact ⟨fun h => ⟨ne_of_lt hi, h⟩, fun h => h.2⟩
  · by_cases he : i = ν
    · subst i
      have hp := hFG.positive
      simp [negativeSupport, not_lt_of_ge hp.le]
    · have hνi : ν < i := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm he)
      have hG : ¬ G.gamma i < 0 := fun hh =>
        (not_le_of_gt (hμν.trans hνi)) (hGJ.maximal i hh)
      have hF : ¬ F.gamma i < 0 := fun hh => (not_le_of_gt hνi) (hFG.maximal i hh)
      simp [negativeSupport, hG, hF]

/-- A descent creates a zero at the previous update index. This is the
mechanism ending a consecutive unique-call burst. -/
theorem descent_creates_zero {F G J : Rows (Fin n)} {ν μ : Fin n}
    (hFG : NegativeUpdate F G ν) (hGJ : NegativeUpdate G J μ) (hμν : μ < ν) : J.gamma ν = 0 := by
  have hν : ν ∈ negativeSupport F := by simpa [negativeSupport] using hFG.negative
  have hJν : J.row ν = negativeSupport F :=
    (hGJ.row_other ν (ne_of_gt hμν)).trans hFG.row_at
  have hJμ : J.row μ = (negativeSupport F).erase ν :=
    hGJ.row_at.trans (descent_support hFG hGJ hμν)
  have hsum := Finset.sum_erase_add (negativeSupport F) J.gamma hν
  have hrowν := J.gamma_row ν
  have hrowμ := J.gamma_row μ
  rw [hJν] at hrowν
  rw [hJμ] at hrowμ
  linarith only [hsum, hrowν, hrowμ]

theorem update_indices_ne {F G J : Rows (Fin n)} {ν μ : Fin n}
    (hFG : NegativeUpdate F G ν) (hGJ : NegativeUpdate G J μ) : μ ≠ ν := by
  intro he
  have hp := hFG.positive
  have hn := hGJ.negative
  rw [he] at hn
  linarith

theorem update_indices_increase {F G J : Rows (Fin n)} {ν μ : Fin n}
    (hFG : NegativeUpdate F G ν) (hGJ : NegativeUpdate G J μ) (hJ : UniqueRows J) : ν < μ := by
  have hne := update_indices_ne hFG hGJ
  rcases lt_or_gt_of_ne hne with h | h
  · exact ((hJ ν) (descent_creates_zero hFG hGJ h)).elim
  · exact h

theorem grow_not_unique {n : ℕ} (F : Rows (Fin (n + 1))) : ¬ UniqueRows F.grow := by
  intro h
  exact h 1 (growth_has_zero F)

end
end SPLP.Window
