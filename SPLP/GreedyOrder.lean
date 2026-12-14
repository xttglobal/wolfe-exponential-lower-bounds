/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockGreedy

/-! Construction of a sorted order for every objective and injective tie
order; the order-based oracle specifications are therefore nonvacuous. -/

namespace SPLP.Block
noncomputable section
open scoped Classical
variable {α : Type}

def keyBefore (price : α → ℝ) (tie : α → ℕ) (i j : α) : Prop :=
  price i < price j ∨ (price i = price j ∧ tie i < tie j)

theorem keyBefore_irrefl (price : α → ℝ) (tie : α → ℕ) (i : α) : ¬keyBefore price tie i i := by
  simp [keyBefore]

theorem keyBefore_trans {price : α → ℝ} {tie : α → ℕ} {i j k : α}
    (hij : keyBefore price tie i j) (hjk : keyBefore price tie j k) : keyBefore price tie i k := by
  rcases hij with hij | ⟨hij, htij⟩ <;> rcases hjk with hjk | ⟨hjk, htjk⟩
  · exact Or.inl (hij.trans hjk)
  · exact Or.inl (hjk ▸ hij)
  · exact Or.inl (hij ▸ hjk)
  · exact Or.inr ⟨hij.trans hjk, htij.trans htjk⟩

theorem keyBefore_total {price : α → ℝ} {tie : α → ℕ} (htie : Function.Injective tie)
    {i j : α} (hne : i ≠ j) : keyBefore price tie i j ∨ keyBefore price tie j i := by
  rcases lt_trichotomy (price i) (price j) with h | h | h
  · exact Or.inl (Or.inl h)
  · have ht : tie i ≠ tie j := fun he => hne (htie he)
    rcases lt_or_gt_of_ne ht with hl | hr
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hr⟩)
  · exact Or.inr (Or.inl h)

variable [Fintype α]

def sortedRank (price : α → ℝ) (tie : α → ℕ) (i : α) : ℕ :=
  (Finset.univ.filter (fun j => keyBefore price tie j i)).card

theorem sortedRank_lt_of_keyBefore {price : α → ℝ} {tie : α → ℕ} {i j : α}
    (h : keyBefore price tie i j) : sortedRank price tie i < sortedRank price tie j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, keyBefore_trans (Finset.mem_filter.mp hk).2 h⟩
  · intro heq
    have hi : i ∈ Finset.univ.filter (fun k => keyBefore price tie k j) := by simp [h]
    rw [← heq] at hi
    exact keyBefore_irrefl price tie i (Finset.mem_filter.mp hi).2

theorem sortedRank_sorted (price : α → ℝ) (tie : α → ℕ) (htie : Function.Injective tie) :
    SortedBy price tie (sortedRank price tie) := by
  intro i j
  change sortedRank price tie i < sortedRank price tie j ↔ keyBefore price tie i j
  constructor
  · intro h
    have hne : i ≠ j := by intro he; subst j; omega
    rcases keyBefore_total htie hne with hij | hji
    · exact hij
    · have := sortedRank_lt_of_keyBefore hji
      omega
  · exact sortedRank_lt_of_keyBefore

theorem sortedRank_injective (price : α → ℝ) (tie : α → ℕ) (htie : Function.Injective tie) :
    Function.Injective (sortedRank price tie) := by
  intro i j heq
  by_contra hne
  rcases keyBefore_total (price := price) htie hne with hij | hji
  · have := sortedRank_lt_of_keyBefore hij
    omega
  · have := sortedRank_lt_of_keyBefore hji
    omega

end
end SPLP.Block
