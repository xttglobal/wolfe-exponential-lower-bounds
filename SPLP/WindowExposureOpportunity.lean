/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowHiddenTopBit

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Just before a pivot below r (or growth), all coordinates at or above
r are nonnegative. With the preserved lower prefix, all are nonnegative. -/
theorem nonnegative_before_descent {n : ℕ} (F : Rows (Fin n)) (r : Fin n)
    (W : Finset (Fin n)) (ha : Admissible F W) (hW : ∀ j ∈ W, j < r)
    (hbelow : ∀ j < r, 0 ≤ F.gamma j) : ∀ j, 0 ≤ F.gamma j := by
  intro j
  by_cases hj : j < r
  · exact hbelow j hj
  · by_contra hn
    exact hj (hW j (ha.2 j (lt_of_not_ge hn)))

/-- At an interval endpoint, including any lower gamma of size at least
one forces the top to be eligible. This also handles the initial row via 0. -/
theorem top_eligible_of_marked {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hnonneg : ∀ j : Fin n, 0 ≤ F.gamma j.castSucc)
    (hmark : r.castSucc ∈ F.row (Fin.last n)) (hr : 1 ≤ F.gamma r.castSucc) :
    F.gamma (Fin.last n) ≤ 0 := by
  have hm : r.castSucc ∈ (F.row (Fin.last n)).erase (Fin.last n) := by
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r, hmark⟩
  have hs : F.gamma r.castSucc ≤ ∑ j ∈ (F.row (Fin.last n)).erase (Fin.last n), F.gamma j := by
    apply Finset.single_le_sum _ hm
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    exact hnonneg i
  have he := Finset.sum_erase_add (F.row (Fin.last n)) F.gamma (F.diagonal (Fin.last n))
  rw [F.gamma_row] at he
  linarith

/-- The marked opportunity at the end of a record-pivot interval. The
prefix and interval are literal admissible paths; only the stored bit's
membership is supplied, for the probabilistic exposure argument to reveal. -/
theorem counted_interval_eligible {n : ℕ} {F H J D : Rows (Fin (n + 1))} (r : Fin n)
    (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (hprefix : AbovePath r.castSucc F H) (hpivot : PivotStep H J r.castSucc)
    (hinterval : AbovePath r.castSucc J D)
    (W : Finset (Fin n)) (ha : Admissible D.dropLast W) (hW : ∀ j ∈ W, j < r)
    (hmark : r.castSucc ∈ D.row (Fin.last n)) : D.gamma (Fin.last n) ≤ 0 := by
  obtain ⟨_, hlarge, hbelow⟩ := first_counting_pivot hprefix hF hr hpivot
  have hlow : ∀ j < r, 0 ≤ D.dropLast.gamma j := by
    intro j hj
    rw [gamma_dropLast, hinterval.gamma_le j.castSucc (show j.castSucc ≤ r.castSucc from hj.le),
      hbelow j.castSucc (show j.castSucc < r.castSucc from hj)]
    split_ifs <;> norm_num
  have hnonneg := nonnegative_before_descent D.dropLast r W ha hW hlow
  apply top_eligible_of_marked D r (fun j => by simpa only [gamma_dropLast] using hnonneg j) hmark
  rwa [hinterval.gamma_le r.castSucc le_rfl]

theorem top_enters_of_eligible_counting {n : ℕ} (F : Rows (Fin (n + 1)))
    (τ : Fin (n + 1) → Bool) (he : F.gamma (Fin.last n) ≤ 0) (ht : τ (Fin.last n) = true) :
    Fin.last n ∈ fixedSupport F τ := by
  apply (mem_fixedSupport F τ _).mpr
  rcases lt_or_eq_of_le he with hn | hz
  · exact Or.inl hn
  · exact Or.inr ⟨hz, ht⟩

/-- Every initial e_0 row contains the bottom coordinate, independently
of the rest of the triangular entry shape. -/
theorem NaturalGamma.bottom_mem {n : ℕ} {F : Rows (Fin (n + 1))}
    (h : NaturalGamma F) (j : Fin (n + 1)) : (0 : Fin (n + 1)) ∈ F.row j := by
  by_contra hn
  have hs : ∑ i ∈ F.row j, F.gamma i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i.val ≠ 0 := by
      intro hz
      have he : i = 0 := Fin.ext hz
      exact hn (he ▸ hi)
    rw [h i, if_neg hne]
  rw [F.gamma_row] at hs
  norm_num at hs

theorem admissible_bottom_absent {n : ℕ} (F : Rows (Fin (n + 1)))
    (W : Finset (Fin (n + 1))) (ha : Admissible F W) : (0 : Fin (n + 1)) ∉ W := by
  intro hm
  have hh := ha.1 0 hm
  have hg := gamma_at_zero F 0 rfl
  linarith

/-- At a refresh, the stored bit of any still-zero lower coordinate is
exactly that call's counting coin. It excludes the positive bottom. -/
theorem refreshed_top_bit {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ)
    (hm : ∀ j ∈ fixedSupport F τ, j ≤ Fin.last n) (r : Fin n) (hz : F.gamma r.castSucc = 0) :
    (r.castSucc ∈ (F.replace (fixedSupport F τ) (Fin.last n) ht hm).row (Fin.last n) ↔
      τ r.castSucc = true) ∧
    (0 : Fin (n + 1)) ∉ (F.replace (fixedSupport F τ) (Fin.last n) ht hm).row (Fin.last n) := by
  constructor
  · simp [Rows.replace, hz]
  · simpa [Rows.replace] using admissible_bottom_absent F _ (fixedSupport_admissible F τ)

end
end SPLP.Window
