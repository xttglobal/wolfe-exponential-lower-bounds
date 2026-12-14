/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUniqueUpdates
import Mathlib.Order.Fin.Basic

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- A consecutive block of unique calls in one fixed window. Every call
except the last must replace a row, since growth leaves that window. -/
theorem row_burst_bound {n L : ℕ} (F : ℕ → Rows (Fin n))
    (hunique : ∀ t < L, UniqueRows (F t))
    (hstep : ∀ t, t + 1 < L → ∃ ν, NegativeUpdate (F t) (F (t + 1)) ν) :
    L ≤ max 1 (n - 1) := by
  by_cases hsmall : L ≤ 1
  · exact hsmall.trans (le_max_left _ _)
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    choose ν hν using fun i : Fin (m + 1) => hstep i.val (by omega)
    have hlo (i : Fin (m + 1)) : 2 ≤ (ν i).val := negative_index_ge_two (F i.val) _ (hν i).negative
    let f : Fin (m + 1) → Fin (n - 2) := fun i => ⟨(ν i).val - 2, by have := (ν i).isLt; have := hlo i; omega⟩
    have hf : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hh := update_indices_increase (hν i.castSucc) (hν i.succ)
        (hunique (i.val + 2) (by omega))
      have h₁ := hlo i.castSucc
      have h₂ := hlo i.succ
      change (ν i.castSucc).val - 2 < (ν i.succ).val - 2
      change (ν i.castSucc).val < (ν i.succ).val at hh
      omega
    have hc := Fintype.card_le_of_injective f hf.injective
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    omega

end
end SPLP.Window
