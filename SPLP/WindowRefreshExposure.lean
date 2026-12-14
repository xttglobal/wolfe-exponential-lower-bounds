/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.FiniteTwoCoinExposure
import SPLP.WindowExposureOpportunity

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- The literal top-refresh decision under one fresh coin word. If the
top is not selected, the top layer makes no replacement at this stage. -/
def topRefreshChoice {n : ℕ} (F : Rows (Fin (n + 1))) (τ : Fin (n + 1) → Bool) : Rows (Fin (n + 1)) :=
  if ht : Fin.last n ∈ fixedSupport F τ then
    F.replace (fixedSupport F τ) (Fin.last n) ht (fun j _ => Fin.le_last j)
  else F

theorem top_selected_flip_iff {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (τ : Fin (n + 1) → Bool) :
    Fin.last n ∈ fixedSupport F (FiniteCoins.flipAt τ r.castSucc) ↔
      Fin.last n ∈ fixedSupport F τ := by
  simp only [mem_fixedSupport,
    FiniteCoins.flipAt_other τ r.castSucc (Fin.last n) (Fin.castSucc_ne_last r).symm]

/-- Revealing both the top decision and the entire post-decision gamma
does not reveal a fresh stored bit at a still-zero lower coordinate. -/
theorem topRefreshChoice_flip_gamma {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (τ : Fin (n + 1) → Bool) :
    (topRefreshChoice F (FiniteCoins.flipAt τ r.castSucc)).gamma = (topRefreshChoice F τ).gamma := by
  by_cases ht : Fin.last n ∈ fixedSupport F τ
  · have hu := (top_selected_flip_iff F r τ).mpr ht
    have he := refreshed_top_equivalent F r τ (FiniteCoins.flipAt τ r.castSucc)
      (fun j hj => (FiniteCoins.flipAt_other τ r.castSucc j hj).symm) ht hu
      (fun j _ => Fin.le_last j) (fun j _ => Fin.le_last j)
    have hzero : (F.replace (fixedSupport F τ) (Fin.last n) ht
        (fun j _ => Fin.le_last j)).gamma r.castSucc = 0 := by
      rw [gamma_replace_below F _ _ ht _ _ (Fin.castSucc_lt_last r), hz]
    simpa only [topRefreshChoice, dif_pos ht, dif_pos hu] using (he.gamma_eq hzero).symm
  · have hu : Fin.last n ∉ fixedSupport F (FiniteCoins.flipAt τ r.castSucc) := by
      simpa only [top_selected_flip_iff] using ht
    simp only [topRefreshChoice, dif_neg ht, dif_neg hu]

theorem topRefreshChoice_mem_zero {n : ℕ} (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (τ : Fin (n + 1) → Bool)
    (ht : Fin.last n ∈ fixedSupport F τ) :
    r.castSucc ∈ (topRefreshChoice F τ).row (Fin.last n) ↔ τ r.castSucc = true := by
  simpa only [topRefreshChoice, dif_pos ht] using
    (refreshed_top_bit F τ ht (fun j _ => Fin.le_last j) r hz).1

/-- Concrete exposure identity for an actual top refresh. The event
reveals that a refresh occurred and reveals the entire resulting gamma. -/
theorem top_refresh_coin_mass {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (z : Fin (n + 1) → ℝ) :
    FiniteCoins.mass b (fun τ =>
      (Fin.last n ∈ fixedSupport F τ ∧ (topRefreshChoice F τ).gamma = z) ∧ τ r.castSucc = true) =
      b * FiniteCoins.mass b (fun τ => Fin.last n ∈ fixedSupport F τ ∧ (topRefreshChoice F τ).gamma = z) := by
  apply FiniteCoins.mass_exposed_bit b (fun _ => r.castSucc) (fun _ => rfl)
  intro τ
  change (Fin.last n ∈ fixedSupport F (FiniteCoins.flipAt τ r.castSucc) ∧
      (topRefreshChoice F (FiniteCoins.flipAt τ r.castSucc)).gamma = z) ↔ _
  rw [top_selected_flip_iff, topRefreshChoice_flip_gamma F r hz τ]

theorem top_refresh_stored_mass {n : ℕ} (b : ℝ) (F : Rows (Fin (n + 1))) (r : Fin n)
    (hz : F.gamma r.castSucc = 0) (z : Fin (n + 1) → ℝ) :
    FiniteCoins.mass b (fun τ =>
      (Fin.last n ∈ fixedSupport F τ ∧ (topRefreshChoice F τ).gamma = z) ∧
        r.castSucc ∈ (topRefreshChoice F τ).row (Fin.last n)) =
      b * FiniteCoins.mass b (fun τ => Fin.last n ∈ fixedSupport F τ ∧ (topRefreshChoice F τ).gamma = z) := by
  calc
    _ = FiniteCoins.mass b (fun τ =>
        (Fin.last n ∈ fixedSupport F τ ∧ (topRefreshChoice F τ).gamma = z) ∧ τ r.castSucc = true) := by
      apply FiniteCoins.mass_congr
      intro τ
      constructor
      · rintro ⟨hp, hm⟩
        exact ⟨hp, (topRefreshChoice_mem_zero F r hz τ hp.1).mp hm⟩
      · rintro ⟨hp, hm⟩
        exact ⟨hp, (topRefreshChoice_mem_zero F r hz τ hp.1).mpr hm⟩
    _ = _ := top_refresh_coin_mass b F r hz z

end
end SPLP.Window
