/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SubmodularDirection
import SPLP.RegularSimplexTheorem

namespace SPLP.Submodular
noncomputable section
open scoped Classical Pointwise
variable {α : Type} [Fintype α] [DecidableEq α]

def baseDual (f : Finset α → ℝ) (S : Finset α) : ℝ := f (Finset.univ \ S) - f Finset.univ

theorem baseDual_submodular {f : Finset α → ℝ} (hf : IsSubmodular f) :
    IsSubmodular (baseDual f) := by
  intro S T
  have h := hf (Finset.univ \ S) (Finset.univ \ T)
  simp only [baseDual, Finset.sdiff_union_distrib, Finset.sdiff_inter_distrib_right]
  linarith

theorem baseDual_empty (f : Finset α → ℝ) : baseDual f ∅ = 0 := by simp [baseDual]

theorem baseDual_mem {f : Finset α → ℝ} (h0 : f ∅ = 0) (x : EuclideanSpace ℝ α) :
    -x ∈ basePolytope (baseDual f) ↔ x ∈ basePolytope f := by
  constructor
  · intro hx
    have ht : ∑ i, x i = f Finset.univ := by
      have h := hx.1
      simp [baseDual, h0, Finset.sum_neg_distrib] at h
      linarith
    refine ⟨ht, ?_⟩
    intro S
    have h := hx.2 (Finset.univ \ S)
    have hs := Finset.sum_sdiff (f := fun i => x i) (Finset.subset_univ S)
    simp only [baseDual, Finset.sdiff_sdiff_self_left, Finset.univ_inter,
      PiLp.neg_apply, Finset.sum_neg_distrib] at h
    rw [ht] at hs
    linarith
  · intro hx
    constructor
    · simp [baseDual, h0, Finset.sum_neg_distrib, hx.1]
    · intro S
      have h := hx.2 (Finset.univ \ S)
      have hs := Finset.sum_sdiff (f := fun i => x i) (Finset.subset_univ S)
      rw [hx.1] at hs
      simp only [baseDual, PiLp.neg_apply, Finset.sum_neg_distrib]
      linarith

theorem basePolytope_convex (f : Finset α → ℝ) : Convex ℝ (basePolytope f) := by
  intro x hx y hy a b ha hb hab
  constructor
  · change subsetSum Finset.univ (a • x + b • y) = f Finset.univ
    have hx' : subsetSum Finset.univ x = f Finset.univ := hx.1
    have hy' : subsetSum Finset.univ y = f Finset.univ := hy.1
    simp only [map_add, map_smul, smul_eq_mul, hx', hy', ← add_mul, hab, one_mul]
  · intro S
    change subsetSum S (a • x + b • y) ≤ f S
    have h1 := mul_le_mul_of_nonneg_left (hx.2 S) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 S) hb
    change a * subsetSum S x ≤ a * f S at h1
    change b * subsetSum S y ≤ b * f S at h2
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      _ ≤ a * f S + b * f S := add_le_add h1 h2
      _ = f S := by rw [← add_mul, hab, one_mul]

def hit (Q S : Finset α) : ℝ := if (S ∩ Q).Nonempty then 1 else 0
def positiveSimplexFunction (p : EuclideanSpace ℝ α) (w : ℝ) (Q S : Finset α) : ℝ :=
  subsetSum S p + w * hit Q S
def negativeSimplexFunction (p : EuclideanSpace ℝ α) (w : ℝ) (Q S : Finset α) : ℝ :=
  subsetSum S p + w * if Q ⊆ S then 1 else 0

theorem hit_bounds (Q S : Finset α) : 0 ≤ hit Q S ∧ hit Q S ≤ 1 := by
  unfold hit; split_ifs <;> norm_num

theorem hit_submodular (Q : Finset α) : IsSubmodular (hit Q) := by
  intro S T
  have hU : ((S ∪ T) ∩ Q).Nonempty ↔ (S ∩ Q).Nonempty ∨ (T ∩ Q).Nonempty := by
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hiST, hiQ⟩ := Finset.mem_inter.mp hi
      rcases Finset.mem_union.mp hiST with hiS | hiT
      · exact Or.inl ⟨i, Finset.mem_inter.mpr ⟨hiS, hiQ⟩⟩
      · exact Or.inr ⟨i, Finset.mem_inter.mpr ⟨hiT, hiQ⟩⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩⟩
      · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩⟩
  by_cases hI : ((S ∩ T) ∩ Q).Nonempty
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨hiST, hiQ⟩ := Finset.mem_inter.mp hi
    have hS : (S ∩ Q).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hiST).1, hiQ⟩⟩
    have hT : (T ∩ Q).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hiST).2, hiQ⟩⟩
    norm_num only [hit, hU, hS, hT, show ((S ∩ T) ∩ Q).Nonempty from ⟨i, hi⟩,
      true_or, if_true]
  · by_cases hS : (S ∩ Q).Nonempty <;> by_cases hT : (T ∩ Q).Nonempty <;>
      norm_num only [hit, hU, hS, hT, hI, true_or, or_true, false_or, or_false, if_true, if_false]

theorem positiveSimplex_submodular (p : EuclideanSpace ℝ α) {w : ℝ} (hw : 0 ≤ w) (Q : Finset α) :
    IsSubmodular (positiveSimplexFunction p w Q) := by
  intro S T
  have hm := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => p i)
  have hh := mul_le_mul_of_nonneg_left (hit_submodular Q S T) hw
  unfold positiveSimplexFunction subsetSum
  change (∑ i ∈ S ∪ T, p i) + w * hit Q (S ∪ T) +
    ((∑ i ∈ S ∩ T, p i) + w * hit Q (S ∩ T)) ≤
    (∑ i ∈ S, p i) + w * hit Q S + ((∑ i ∈ T, p i) + w * hit Q T)
  linarith

@[simp] theorem positiveSimplex_empty (p : EuclideanSpace ℝ α) (w : ℝ) (Q : Finset α) :
    positiveSimplexFunction p w Q ∅ = 0 := by simp [positiveSimplexFunction, subsetSum, hit]

theorem positiveSimplex_univ (p : EuclideanSpace ℝ α) (w : ℝ) {Q : Finset α} (hQ : Q.Nonempty) :
    positiveSimplexFunction p w Q Finset.univ = subsetSum Finset.univ p + w := by
  simp [positiveSimplexFunction, hit, hQ]

theorem negativeSimplex_dual (p : EuclideanSpace ℝ α) (w : ℝ) {Q : Finset α} (hQ : Q.Nonempty) :
    negativeSimplexFunction p w Q = baseDual (positiveSimplexFunction (-p) (-w) Q) := by
  funext S
  have hhit : ((Finset.univ \ S) ∩ Q).Nonempty ↔ ¬Q ⊆ S := by
    simp only [Finset.nonempty_iff_ne_empty, ne_eq]
    constructor
    · intro h hsub
      apply h
      ext i
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun ⟨hi, hiQ⟩ => hi (hsub hiQ)
    · intro h he
      apply h
      intro i hiQ
      by_contra hi
      have hm : i ∈ (Finset.univ \ S) ∩ Q := by simp [hi, hiQ]
      rw [he] at hm
      exact Finset.notMem_empty i hm
  have hs : subsetSum (Finset.univ \ S) p + subsetSum S p = subsetSum Finset.univ p :=
    Finset.sum_sdiff (f := fun i => p i) (Finset.subset_univ S)
  simp only [negativeSimplexFunction, baseDual, positiveSimplexFunction, map_neg, hit, hhit]
  by_cases h : Q ⊆ S <;> simp [h, hQ] <;> linarith

theorem negativeSimplex_submodular (p : EuclideanSpace ℝ α) {w : ℝ} (hw : w ≤ 0)
    {Q : Finset α} (hQ : Q.Nonempty) : IsSubmodular (negativeSimplexFunction p w Q) := by
  rw [negativeSimplex_dual p w hQ]
  exact baseDual_submodular (positiveSimplex_submodular (-p) (neg_nonneg.mpr hw) Q)

theorem negativeSimplex_empty (p : EuclideanSpace ℝ α) (w : ℝ) {Q : Finset α} (hQ : Q.Nonempty) :
    negativeSimplexFunction p w Q ∅ = 0 := by rw [negativeSimplex_dual p w hQ, baseDual_empty]

end
end SPLP.Submodular
