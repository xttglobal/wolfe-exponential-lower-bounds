/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGeometricBounds

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem solve_lower_tail {κ : Type} [Fintype κ] [LinearOrder κ]
    (F : Rows κ) (q : κ → ℝ) (i : κ) :
    q i - ∑ j ∈ Finset.univ.filter (fun j => i < j), |F.solve q j| ≤ F.solve q i := by
  let C := Finset.univ.filter (fun j => i ∈ F.row j)
  have hi : i ∈ C := by simp [C, F.diagonal]
  have hs : ∑ j ∈ C, F.solve q j = q i := by
    simpa only [C, Finset.sum_filter] using F.solve_column q i
  have he := Finset.sum_erase_add C (F.solve q) hi
  rw [hs] at he
  have hsub : C.erase i ⊆ Finset.univ.filter (fun j => i < j) := by
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (F.lower j i (Finset.mem_filter.mp hj).2) (Ne.symm hji)⟩
  have hsum := (Finset.sum_le_sum (fun j (_ : j ∈ C.erase i) => le_abs_self (F.solve q j))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => abs_nonneg (F.solve q j)))
  linarith

/-- A signed lower bound complementary to the absolute backward estimate. -/
theorem solve_geometric_lower {n : ℕ} (F : Rows (Fin n)) (q : Fin n → ℝ)
    {A B ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hhalf : ρ < 1 / 2)
    (hq : ∀ i, |q i| ≤ A * ρ ^ i.val) (hlo : ∀ i, B * ρ ^ i.val ≤ q i) (i : Fin n) :
    (B - A * ρ / (1 - 2 * ρ)) * ρ ^ i.val ≤ F.solve q i := by
  have ht := solve_geometric_tail F q hA hρ hhalf hq (i.val + 1)
  have hfilter : Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val) =
      Finset.univ.filter (fun j : Fin n => i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hfilter, pow_succ] at ht
  have h := solve_lower_tail F q i
  have hid : (B - A * ρ / (1 - 2 * ρ)) * ρ ^ i.val =
      B * ρ ^ i.val - A * (ρ ^ i.val * ρ) / (1 - 2 * ρ) := by ring
  rw [hid]
  linarith [hlo i]

end
end SPLP.Window
