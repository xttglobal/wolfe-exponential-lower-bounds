/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowIncidence

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {κ : Type} [Fintype κ] [LinearOrder κ]

theorem abs_le_of_row_sum (z : κ → ℝ) (S : Finset κ) {i : κ} (hi : i ∈ S)
    {q : ℝ} (hs : ∑ j ∈ S, z j = q) :
    |z i| ≤ |q| + ∑ j ∈ S.erase i, |z j| := by
  have he := Finset.sum_erase_add S z hi
  rw [hs] at he
  have hz : z i = q - ∑ j ∈ S.erase i, z j := by linarith
  rw [hz]
  exact (abs_sub q _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))

theorem gamma_recurrence (F : Rows κ) (i : κ) :
    |F.gamma i| ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j => j < i), |F.gamma j| := by
  have h := abs_le_of_row_sum F.gamma (F.row i) (F.diagonal i) (F.gamma_row i)
  simp only [abs_one] at h
  apply h.trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (F.lower i j hj) hji⟩
  · intro j _ _
    exact abs_nonneg _

theorem solve_recurrence (F : Rows κ) (q : κ → ℝ) (i : κ) :
    |F.solve q i| ≤ |q i| + ∑ j ∈ Finset.univ.filter (fun j => i < j), |F.solve q j| := by
  let C := Finset.univ.filter (fun j => i ∈ F.row j)
  have hi : i ∈ C := by simp [C, F.diagonal]
  have hs : ∑ j ∈ C, F.solve q j = q i := by
    simpa only [C, Finset.sum_filter] using F.solve_column q i
  apply (abs_le_of_row_sum _ C hi hs).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (F.lower j i hj') (Ne.symm hji)⟩
  · intro j _ _
    exact abs_nonneg _

/-- Forward-substitution comparison is independent of the particular
triangular incidence rows. The scalar bound can be engineered separately. -/
theorem gamma_majorant (F : Rows κ) (v : κ → ℝ)
    (hv : ∀ i, 1 + ∑ j ∈ Finset.univ.filter (fun j => j < i), v j ≤ v i) :
    ∀ i, |F.gamma i| ≤ v i := by
  intro i
  by_contra hi
  let B := Finset.univ.filter (fun j => v j < |F.gamma j|)
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hi⟩⟩
  let r := B.min' hB
  have hr : v r < |F.gamma r| := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
  have hlo (j : κ) (hj : j < r) : |F.gamma j| ≤ v j := by
    by_contra h
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩
    exact (not_le_of_gt hj) (Finset.min'_le B j hjB)
  have hb := (gamma_recurrence F r).trans ((add_le_add le_rfl
    (Finset.sum_le_sum (fun j hj => hlo j (Finset.mem_filter.mp hj).2))).trans (hv r))
  exact (not_le_of_gt hr) hb

/-- Backward-substitution comparison, valid for arbitrary signed right-hand
sides. No enumeration of inverses or rows is needed by its consumers. -/
theorem solve_majorant (F : Rows κ) (q v : κ → ℝ)
    (hv : ∀ i, |q i| + ∑ j ∈ Finset.univ.filter (fun j => i < j), v j ≤ v i) :
    ∀ i, |F.solve q i| ≤ v i := by
  intro i
  by_contra hi
  let B := Finset.univ.filter (fun j => v j < |F.solve q j|)
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hi⟩⟩
  let r := B.max' hB
  have hr : v r < |F.solve q r| := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
  have hhi (j : κ) (hj : r < j) : |F.solve q j| ≤ v j := by
    by_contra h
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩
    exact (not_le_of_gt hj) (Finset.le_max' B j hjB)
  have hb := (solve_recurrence F q r).trans ((add_le_add le_rfl
    (Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_filter.mp hj).2))).trans (hv r))
  exact (not_le_of_gt hr) hb

end
end SPLP.Window
