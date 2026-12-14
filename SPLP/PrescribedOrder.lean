/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GreedyOrder

/-! Every prescribed finite total order can be obtained by relabelling.
Ranks need not be consecutive: their numbers of predecessors give a canonical
bijection with `Fin (card α)`. -/
namespace SPLP.Relabel
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α]

theorem sortedRank_lt_card (price : α → ℝ) (tie : α → ℕ) (i : α) :
    Block.sortedRank price tie i < Fintype.card α := by
  change (Finset.univ.filter (fun j => Block.keyBefore price tie j i)).card < _
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hi : i ∈ Finset.univ.filter (fun j => Block.keyBefore price tie j i) := by rw [h]; simp
  exact Block.keyBefore_irrefl price tie i (Finset.mem_filter.mp hi).2

def orderIndex (tie : α → ℕ) (i : α) : Fin (Fintype.card α) :=
  ⟨Block.sortedRank (fun _ => 0) tie i, sortedRank_lt_card _ _ _⟩

theorem orderIndex_lt (tie : α → ℕ) (ht : Function.Injective tie) (i j : α) :
    orderIndex tie i < orderIndex tie j ↔ tie i < tie j := by
  change Block.sortedRank (fun _ => 0) tie i < Block.sortedRank (fun _ => 0) tie j ↔ _
  simpa using Block.sortedRank_sorted (fun _ => 0) tie ht i j

def orderEquiv (tie : α → ℕ) (ht : Function.Injective tie) : α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective (orderIndex tie) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Block.sortedRank_injective (fun _ => 0) tie ht (congrArg Fin.val h), by simp⟩)

/-- No restriction on the prescribed order is assumed. -/
theorem exists_order_relabelling (source target : α → ℕ)
    (hs : Function.Injective source) (ht : Function.Injective target) :
    ∃ e : α ≃ α, ∀ i j, target (e i) < target (e j) ↔ source i < source j := by
  let e := (orderEquiv source hs).trans (orderEquiv target ht).symm
  refine ⟨e, ?_⟩
  intro i j
  rw [← orderIndex_lt target ht, ← orderIndex_lt source hs]
  have h (i : α) : orderIndex target (e i) = orderIndex source i :=
    (orderEquiv target ht).apply_symm_apply _
  rw [h, h]

def matchingOrder (b : ℕ) : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ :=
  Sum.elim (fun j => 2 * j.val + 1) (fun j => 2 * j.val)

theorem matchingOrder_injective (b : ℕ) : Function.Injective (matchingOrder b) := by
  intro i j h
  cases i <;> cases j <;> simp only [matchingOrder, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1; apply Fin.ext; omega
  · omega
  · omega
  · congr 1; apply Fin.ext; omega

theorem matchingOrder_lower (b : ℕ) (j : Fin (b + 1)) :
    matchingOrder b (.inr j) < matchingOrder b (.inl j) := by
  change 2 * j.val < 2 * j.val + 1
  omega

def starOrder (b : ℕ) : Option (Fin (b + 1)) → ℕ :=
  fun i => Option.elim i (b + 1) Fin.val

theorem starOrder_injective (b : ℕ) : Function.Injective (starOrder b) := by
  intro i j h
  cases i <;> cases j <;> simp only [starOrder, Option.elim] at h
  · rfl
  · omega
  · omega
  · congr 1; exact Fin.ext h

theorem starOrder_lower (b : ℕ) (j : Fin (b + 1)) :
    starOrder b (some j) < starOrder b none := j.isLt

end
end SPLP.Relabel
