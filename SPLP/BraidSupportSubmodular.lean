/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BraidNormalFan

/-! Recover a normalized submodular function from geometric chamber
compatibility. Maxima are derived from the normal cones themselves;
compactness is not an extra premise of this implication. -/
namespace SPLP.Braid
noncomputable section
open scoped Classical
open Submodular
variable {α : Type} [Fintype α] [DecidableEq α]

def support (P : Set (EuclideanSpace ℝ α)) (S : Finset α) : ℝ :=
  sSup ((subsetSum S) '' P)

theorem support_eq_of_max {P : Set (EuclideanSpace ℝ α)} {S : Finset α}
    {v : EuclideanSpace ℝ α} (hv : v ∈ P)
    (hmax : ∀ x ∈ P, subsetSum S x ≤ subsetSum S v) :
    support P S = subsetSum S v := by
  have hg : IsGreatest ((subsetSum S) '' P) (subsetSum S v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact hmax x hx
  exact hg.isLUB.csSup_eq ⟨_, hg.1⟩

theorem support_eq_of_indicator {P : Set (EuclideanSpace ℝ α)}
    {S : Finset α} {v : EuclideanSpace ℝ α} (hv : v ∈ P)
    (hmin : negativeIndicator S ∈ normalCone P v) :
    support P S = subsetSum S v := by
  apply support_eq_of_max hv
  intro x hx
  have h := hmin x hx
  rw [inner_negativeIndicator, inner_negativeIndicator] at h
  linarith

theorem support_attained {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P) (S : Finset α) :
    ∃ v ∈ P, support P S = subsetSum S v ∧ ∀ x ∈ P, subsetSum S x ≤ subsetSum S v := by
  obtain ⟨rank, hrank, hs⟩ := exists_sorted_rank (negativeIndicator S)
  obtain ⟨v, hv, hopt⟩ := hP rank hrank
  have hmin := hopt hs
  refine ⟨v, hv, support_eq_of_indicator hv hmin, ?_⟩
  intro x hx
  have h := hmin x hx
  rw [inner_negativeIndicator, inner_negativeIndicator] at h
  linarith

theorem subsetSum_le_support {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P)
    {x : EuclideanSpace ℝ α} (hx : x ∈ P) (S : Finset α) : subsetSum S x ≤ support P S := by
  obtain ⟨v, hv, he, hmax⟩ := support_attained hP S
  rw [he]
  exact hmax x hx

theorem support_empty {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P) : support P ∅ = 0 := by
  obtain ⟨v, _, he, _⟩ := support_attained hP ∅
  simpa [subsetSum] using he

/-- A single chamber simultaneously contains the negative indicators
of any nested pair. The three-level objective constructs its order. -/
theorem nested_indicator_chamber {A B : Finset α} (hAB : A ⊆ B) :
    ∃ rank : α → ℕ, Function.Injective rank ∧
      negativeIndicator A ∈ chamber rank ∧ negativeIndicator B ∈ chamber rank := by
  let price : EuclideanSpace ℝ α :=
    WithLp.toLp 2 (fun i => if i ∈ A then (-2 : ℝ) else if i ∈ B then -1 else 0)
  obtain ⟨rank, hrank, hs⟩ := exists_sorted_rank price
  refine ⟨rank, hrank, ?_, ?_⟩
  · intro i j hij
    have h := hs i j hij
    change (if i ∈ A then (-1 : ℝ) else 0) ≤ if j ∈ A then -1 else 0
    by_cases hi : i ∈ A
    · simp only [if_pos hi]; split_ifs <;> norm_num
    · by_cases hj : j ∈ A
      · simp only [price, WithLp.ofLp_toLp, if_neg hi, if_pos hj] at h
        split_ifs at h <;> norm_num at h
      · simp [hi, hj]
  · intro i j hij
    have h := hs i j hij
    change (if i ∈ B then (-1 : ℝ) else 0) ≤ if j ∈ B then -1 else 0
    by_cases hi : i ∈ B
    · simp only [if_pos hi]; split_ifs <;> norm_num
    · have hiA : i ∉ A := fun ha => hi (hAB ha)
      by_cases hj : j ∈ B
      · simp only [price, WithLp.ofLp_toLp, if_neg hiA, if_neg hi, if_pos hj] at h
        split_ifs at h <;> norm_num at h
      · simp [hi, hj]

theorem nested_support_attained {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P)
    {A B : Finset α} (hAB : A ⊆ B) :
    ∃ v ∈ P, support P A = subsetSum A v ∧ support P B = subsetSum B v := by
  obtain ⟨rank, hrank, hA, hB⟩ := nested_indicator_chamber hAB
  obtain ⟨v, hv, hopt⟩ := hP rank hrank
  exact ⟨v, hv, support_eq_of_indicator hv (hopt hA), support_eq_of_indicator hv (hopt hB)⟩

theorem support_submodular {P : Set (EuclideanSpace ℝ α)} (hP : Compatible P) :
    IsSubmodular (support P) := by
  intro S T
  obtain ⟨v, hv, hI, hU⟩ := nested_support_attained hP
    (show S ∩ T ⊆ S ∪ T from Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
  have hS := subsetSum_le_support hP hv S
  have hT := subsetSum_le_support hP hv T
  rw [hU, hI]
  have hm := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => v i)
  change (∑ i ∈ S ∪ T, v i) + (∑ i ∈ S ∩ T, v i) ≤ support P S + support P T
  rw [hm]
  exact add_le_add hS hT

end
end SPLP.Braid
