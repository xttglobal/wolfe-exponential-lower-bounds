/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestSpecialCases

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- The endpoint listing of an oriented matching, on arbitrary vertex labels. -/
def matchingLabels (F : OrientedGraph α ι) : ι ⊕ ι → α := Sum.elim F.tail F.head

omit [Fintype α] in
theorem matching_function_labels (F : OrientedGraph α ι) (A B : ι → ℝ) (S : Finset α) :
    setFunction F A B S = Block.setFunction A B 0
      (Finset.univ.filter (fun v => matchingLabels F v ∈ S)) := by
  simp [setFunction, edgeValue, Block.setFunction, Block.value, matchingLabels]

omit [Fintype ι] in
/-- Disjoint matching endpoints give the Gram matrix, independently of the
names of the vertices and including the empty matching. -/
theorem matching_gram_labels (F : OrientedGraph α ι)
    (h : Function.Injective (matchingLabels F)) (i j : ι) :
    inner ℝ (generator F i) (generator F j) = if i = j then 2 else 0 := by
  have htt : F.tail i = F.tail j ↔ i = j := by
    change matchingLabels F (.inl i) = matchingLabels F (.inl j) ↔ _
    simp only [h.eq_iff, Sum.inl.injEq]
  have hhh : F.head i = F.head j ↔ i = j := by
    change matchingLabels F (.inr i) = matchingLabels F (.inr j) ↔ _
    simp only [h.eq_iff, Sum.inr.injEq]
  have hth : F.tail i ≠ F.head j := by
    exact fun he => Sum.inl_ne_inr (h he)
  have hht : F.head i ≠ F.tail j := by
    exact fun he => Sum.inr_ne_inl (h he)
  rw [inner_generator]
  change ((if F.tail i = F.tail j then (1 : ℝ) else 0) -
    (if F.tail i = F.head j then 1 else 0)) -
    ((if F.head i = F.tail j then 1 else 0) -
    (if F.head i = F.head j then 1 else 0)) = _
  simp only [htt, hhh, if_neg hth, if_neg hht]
  split_ifs <;> norm_num

theorem perfect_matching_labels (F : OrientedGraph α ι)
    (h : Function.Bijective (matchingLabels F)) :
    Fintype.card α = 2 * Fintype.card ι ∧
    (∀ A B S, setFunction F A B S = Block.setFunction A B 0
      (Finset.univ.filter (fun v => matchingLabels F v ∈ S))) ∧
    (∀ i j, inner ℝ (generator F i) (generator F j) = if i = j then 2 else 0) := by
  refine ⟨?_, matching_function_labels F, matching_gram_labels F h.1⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ h)]
  exact matching_card

def starLabels (F : OrientedGraph α ι) (center : α) : Option ι → α :=
  fun v => Option.elim v center F.head

omit [Fintype α] in
theorem star_function_labels (F : OrientedGraph α ι) (center : α)
    (ht : ∀ j, F.tail j = center) (A B : ι → ℝ) (S : Finset α) :
    setFunction F A B S = setFunction (star ι) A B
      (Finset.univ.filter (fun v => starLabels F center v ∈ S)) := by
  simp [setFunction, edgeValue, star, starLabels, ht]

omit [Fintype ι] in
theorem star_gram_labels (F : OrientedGraph α ι) (center : α)
    (ht : ∀ j, F.tail j = center) (h : Function.Injective (starLabels F center))
    (i j : ι) :
    inner ℝ (generator F i) (generator F j) = if i = j then 2 else 1 := by
  have hhh : F.head i = F.head j ↔ i = j := by
    change starLabels F center (some i) = starLabels F center (some j) ↔ _
    simp only [h.eq_iff, Option.some.injEq]
  have hcj : center ≠ F.head j := by
    intro he
    have hf := h (show starLabels F center none = starLabels F center (some j) from he)
    cases hf
  have hic : F.head i ≠ center := by
    intro he
    have hf := h (show starLabels F center (some i) = starLabels F center none from he)
    cases hf
  rw [inner_generator]
  change ((if F.tail i = F.tail j then (1 : ℝ) else 0) -
    (if F.tail i = F.head j then 1 else 0)) -
    ((if F.head i = F.tail j then 1 else 0) -
    (if F.head i = F.head j then 1 else 0)) = _
  simp only [ht, hhh, if_neg hcj, if_neg hic]
  split_ifs <;> norm_num

theorem star_labels (F : OrientedGraph α ι) (center : α)
    (ht : ∀ j, F.tail j = center) (h : Function.Bijective (starLabels F center)) :
    Fintype.card α = Fintype.card ι + 1 ∧
    (∀ A B S, setFunction F A B S = setFunction (star ι) A B
      (Finset.univ.filter (fun v => starLabels F center v ∈ S))) ∧
    (∀ i j, inner ℝ (generator F i) (generator F j) = if i = j then 2 else 1) := by
  refine ⟨?_, star_function_labels F center ht, star_gram_labels F center ht h.1⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ h)]
  exact star_card

end
end SPLP.Forest
