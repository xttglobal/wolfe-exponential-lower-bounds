/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowSubstitution
import Mathlib.Algebra.Order.Field.GeomSum

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem sum_fin_below {n : ℕ} (f : ℕ → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), f j.val) =
      ∑ t ∈ Finset.range i.val, f t := by
  have hs : (Finset.univ.filter (fun j : Fin n => j < i)).image Fin.val = Finset.range i.val := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro ht
      exact ⟨⟨t, ht.trans i.isLt⟩, ht, rfl⟩
  rw [← hs, Finset.sum_image]
  intro a _ b _ h
  exact Fin.val_injective h

theorem sum_fin_tail (f : ℕ → ℝ) (m n : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => m ≤ j.val), f j.val) =
      ∑ t ∈ Finset.Ico m n, f t := by
  have hs : (Finset.univ.filter (fun j : Fin n => m ≤ j.val)).image Fin.val = Finset.Ico m n := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.isLt⟩
    · rintro ⟨hm, hn⟩
      exact ⟨⟨t, hn⟩, hm, rfl⟩
  rw [← hs, Finset.sum_image]
  intro a _ b _ h
  exact Fin.val_injective h

theorem two_pow_prefix (n : ℕ) : 1 + ∑ t ∈ Finset.range n, (2 : ℝ) ^ t = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- The exact exponential gamma bound in the window-chain proof, with
indices shifted so the bottom of the window is zero. -/
theorem gamma_pow_bound {n : ℕ} (F : Rows (Fin n)) (i : Fin n) : |F.gamma i| ≤ (2 : ℝ) ^ i.val := by
  apply gamma_majorant F (fun j => (2 : ℝ) ^ j.val) ?_ i
  intro j
  rw [sum_fin_below, two_pow_prefix]

theorem gamma_zero {n : ℕ} (F : Rows (Fin (n + 1))) : F.gamma 0 = 1 := by
  have hs : F.row 0 = {0} := by
    ext j
    constructor
    · intro hj
      have h := F.lower 0 j hj
      have he : j = 0 := by
        apply Fin.ext
        change j.val = 0
        change j.val ≤ 0 at h
        omega
      simp [he]
    · intro hj
      have he : j = 0 := Finset.mem_singleton.mp hj
      simpa [he] using F.diagonal 0
  simpa [hs] using F.gamma_row 0

/-- Uniform backward-substitution bound for geometrically decreasing
right-hand sides; the proof is independent of the incidence pattern. -/
theorem solve_geometric {n : ℕ} (F : Rows (Fin n)) (q : Fin n → ℝ)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hhalf : ρ < 1 / 2)
    (hq : ∀ i, |q i| ≤ A * ρ ^ i.val) (i : Fin n) :
    |F.solve q i| ≤ (A * (1 - ρ) / (1 - 2 * ρ)) * ρ ^ i.val := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - 2 * ρ := by linarith
  let C := A * (1 - ρ) / (1 - 2 * ρ)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hA h1.le) h2.le
  have hCe : C * (1 - 2 * ρ) = A * (1 - ρ) := div_mul_cancel₀ _ h2.ne'
  apply solve_majorant F q (fun j => C * ρ ^ j.val) ?_ i
  intro j
  have ht : (∑ r ∈ Finset.univ.filter (fun r : Fin n => j < r), ρ ^ r.val) ≤
      ρ ^ (j.val + 1) / (1 - ρ) := by
    change (∑ r ∈ Finset.univ.filter (fun r : Fin n => j.val < r.val), ρ ^ r.val) ≤ _
    simp_rw [← Nat.succ_le_iff]
    rw [sum_fin_tail]
    exact geom_sum_Ico_le_of_lt_one hρ (by linarith)
  rw [← Finset.mul_sum]
  calc
    _ ≤ A * ρ ^ j.val + C * (ρ ^ (j.val + 1) / (1 - ρ)) :=
      add_le_add (hq j) (mul_le_mul_of_nonneg_left ht hC)
    _ = C * ρ ^ j.val := by
      rw [pow_succ]
      field_simp [h1.ne']
      linear_combination -(ρ ^ j.val) * hCe

theorem solve_geometric_tail {n : ℕ} (F : Rows (Fin n)) (q : Fin n → ℝ)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hhalf : ρ < 1 / 2)
    (hq : ∀ i, |q i| ≤ A * ρ ^ i.val) (m : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), |F.solve q i|) ≤
      A * ρ ^ m / (1 - 2 * ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - 2 * ρ := by linarith
  let C := A * (1 - ρ) / (1 - 2 * ρ)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hA h1.le) h2.le
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), C * ρ ^ i.val :=
      Finset.sum_le_sum (fun i _ => solve_geometric F q hA hρ hhalf hq i)
    _ = C * ∑ t ∈ Finset.Ico m n, ρ ^ t := by rw [← Finset.mul_sum, sum_fin_tail]
    _ ≤ C * (ρ ^ m / (1 - ρ)) := mul_le_mul_of_nonneg_left
      (geom_sum_Ico_le_of_lt_one hρ (by linarith)) hC
    _ = _ := by dsimp [C]; field_simp [h1.ne', h2.ne'] <;> ring

end
end SPLP.Window
