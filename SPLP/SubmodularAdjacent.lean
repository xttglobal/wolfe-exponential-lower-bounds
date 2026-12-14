/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SubmodularGreedy
import SPLP.ForcedBlockTies

/-! Adjacent greedy swaps and rigid-pair ties for arbitrary submodular
deformations, including functions which are not direct sums. -/
namespace SPLP.Submodular
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def defect (f : Finset α → ℝ) (i j : α) (P : Finset α) : ℝ :=
  f (insert i P) + f (insert j P) - f P - f (insert i (insert j P))

def RigidPair (f : Finset α → ℝ) (i j : α) : Prop :=
  ∀ P : Finset α, i ∉ P → j ∉ P → 0 < defect f i j P

def rootVector (i j : α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun a => (if a = i then 1 else 0) - if a = j then 1 else 0)

theorem inner_root (y : EuclideanSpace ℝ α) (i j : α) :
    inner ℝ y (rootVector i j) = y i - y j := by
  simp [rootVector, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_sub_distrib,
    sub_mul]

def swapRank (rank : α → ℕ) (i j : α) : α → ℕ := rank ∘ Equiv.swap i j

omit [Fintype α] in
theorem swapRank_injective {rank : α → ℕ} (hrank : Function.Injective rank) (i j : α) :
    Function.Injective (swapRank rank i j) := hrank.comp (Equiv.swap i j).injective

/-- An adjacent pair in the total order; the integer ranks may have gaps. -/
def Adjacent (rank : α → ℕ) (i j : α) : Prop :=
  rank i < rank j ∧ ∀ a, a ≠ i → a ≠ j → rank a < rank i ∨ rank j < rank a

theorem adjacent_prefixes {rank : α → ℕ} (_hrank : Function.Injective rank)
    {i j : α} (hadj : Adjacent rank i j) :
    orderPrefix rank j = insert i (orderPrefix rank i) ∧
    orderPrefix (swapRank rank i j) j = orderPrefix rank i ∧
    orderPrefix (swapRank rank i j) i = insert j (orderPrefix rank i) ∧
    ∀ a, a ≠ i → a ≠ j → orderPrefix (swapRank rank i j) a = orderPrefix rank a := by
  have hij : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hadj.1)
  have hji := hij.symm
  have horder := hadj.1
  have hother (a : α) (hai : a ≠ i) (haj : a ≠ j) := hadj.2 a hai haj
  constructor
  · ext a
    by_cases hai : a = i
    · subst a; simp [orderPrefix, hadj.1]
    by_cases haj : a = j
    · subst a; simp [orderPrefix, hji, not_lt.mpr hadj.1.le]
    simp only [orderPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, hai, false_or]
    rcases hother a hai haj with h | h <;> omega
  constructor
  · ext a
    by_cases hai : a = i
    · subst a; simp [orderPrefix, swapRank, not_lt.mpr hadj.1.le]
    by_cases haj : a = j
    · subst a; simp [orderPrefix, swapRank, not_lt.mpr hadj.1.le]
    simp [orderPrefix, swapRank, Equiv.swap_apply_of_ne_of_ne hai haj]
  constructor
  · ext a
    by_cases hai : a = i
    · subst a; simp [orderPrefix, swapRank, hij]
    by_cases haj : a = j
    · subst a; simp [orderPrefix, swapRank, hadj.1]
    simp only [orderPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, haj, false_or, swapRank, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj]
    rcases hother a hai haj with h | h <;> omega
  · intro a hai haj
    have ha : Equiv.swap i j a = a := Equiv.swap_apply_of_ne_of_ne hai haj
    ext z
    by_cases hzi : z = i
    · subst z
      simp only [orderPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
        swapRank, Function.comp_apply, ha, Equiv.swap_apply_left]
      rcases hother a hai haj with h | h <;> omega
    by_cases hzj : z = j
    · subst z
      simp only [orderPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
        swapRank, Function.comp_apply, ha, Equiv.swap_apply_right]
      rcases hother a hai haj with h | h <;> omega
    simp [orderPrefix, swapRank, ha, Equiv.swap_apply_of_ne_of_ne hzi hzj]

/-- The exact root identity for adjacent greedy vertices, without any submodularity assumption. -/
theorem adjacent_difference (f : Finset α → ℝ) {rank : α → ℕ}
    (hrank : Function.Injective rank) {i j : α} (hadj : Adjacent rank i j) :
    greedyVertex f rank - greedyVertex f (swapRank rank i j) =
      defect f i j (orderPrefix rank i) • rootVector i j := by
  have hij : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hadj.1)
  obtain ⟨hpj, hsj, hsi, ho⟩ := adjacent_prefixes hrank hadj
  ext a
  by_cases hai : a = i
  · subst a
    simp only [PiLp.sub_apply, greedyVertex, hsi, PiLp.smul_apply,
      smul_eq_mul, rootVector, defect, ite_true, if_neg hij, sub_zero, mul_one]
    ring
  by_cases haj : a = j
  · subst a
    simp only [PiLp.sub_apply, greedyVertex, hpj, hsj, PiLp.smul_apply,
      smul_eq_mul, rootVector, defect, ite_true, if_neg hij.symm, zero_sub, mul_neg, mul_one]
    rw [Finset.insert_comm j i]
    ring
  · simp [PiLp.sub_apply, greedyVertex, ho a hai haj, rootVector, hai, haj]

theorem adjacent_distinct {f : Finset α → ℝ} {rank : α → ℕ}
    (hrank : Function.Injective rank) {i j : α} (hadj : Adjacent rank i j)
    (hd : defect f i j (orderPrefix rank i) ≠ 0) :
    greedyVertex f rank ≠ greedyVertex f (swapRank rank i j) := by
  intro he
  have h := adjacent_difference f hrank hadj
  rw [he, sub_self] at h
  have hi := congrArg (fun z => z i) h
  have hij : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hadj.1)
  simp [rootVector, hij] at hi
  exact hd hi.symm

/-- Construct a sorted total order putting any equal-price pair consecutively,
first in their level set. No oracle uniqueness or sorted-order premise. -/
theorem exists_sorted_adjacent (y : EuclideanSpace ℝ α) {i j : α}
    (hij : i ≠ j) (hy : y i = y j) :
    ∃ rank : α → ℕ, Function.Injective rank ∧ Adjacent rank i j ∧
      ∀ a b, rank a < rank b → y a ≤ y b := by
  let base : α → ℕ := fun a => (Fintype.equivFin α a).val
  have hbase : Function.Injective base := fun a b h => (Fintype.equivFin α).injective (Fin.ext h)
  let tie : α → ℕ := fun a => if a = i then 0 else if a = j then 1 else 2 + base a
  have hti : tie i = 0 := by simp [tie]
  have htj : tie j = 1 := by simp [tie, hij.symm]
  have hto (a : α) (hai : a ≠ i) (haj : a ≠ j) : 2 ≤ tie a := by simp [tie, hai, haj]
  have ht : Function.Injective tie := by
    intro a b h
    by_cases hai : a = i
    · subst a
      by_cases hbi : b = i
      · exact hbi.symm
      have hbpos : 0 < tie b := by
        by_cases hbj : b = j <;> simp [tie, hbi, hbj, hij.symm]
      rw [hti] at h
      omega
    by_cases hbi : b = i
    · subst b
      have hapos : 0 < tie a := by
        by_cases haj : a = j <;> simp [tie, hai, haj, hij.symm]
      rw [hti] at h
      omega
    by_cases haj : a = j
    · subst a
      by_cases hbj : b = j
      · exact hbj.symm
      have := hto b hbi hbj
      rw [htj] at h
      omega
    by_cases hbj : b = j
    · subst b
      have := hto a hai haj
      rw [htj] at h
      omega
    apply hbase
    simpa [tie, hai, haj, hbi, hbj] using h
  let rank := Block.sortedRank y tie
  have hs := Block.sortedRank_sorted y tie ht
  refine ⟨rank, Block.sortedRank_injective y tie ht, ⟨?_, ?_⟩, ?_⟩
  · exact (hs i j).mpr (Or.inr ⟨hy, by omega⟩)
  · intro a hai haj
    rcases lt_trichotomy (y a) (y i) with h | h | h
    · exact Or.inl ((hs a i).mpr (Or.inl h))
    · exact Or.inr ((hs j a).mpr (Or.inr ⟨hy.symm.trans h.symm, by have := hto a hai haj; omega⟩))
    · exact Or.inr ((hs j a).mpr (Or.inl (by linarith)))
  · intro a b hab
    rcases (hs a b).mp hab with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

def TiedMinimum (f : Finset α → ℝ) (y : EuclideanSpace ℝ α) : Prop :=
  ∃ u v, u ∈ basePolytope f ∧ v ∈ basePolytope f ∧ u ≠ v ∧
    (∀ x ∈ basePolytope f, inner ℝ u y ≤ inner ℝ x y) ∧
    (∀ x ∈ basePolytope f, inner ℝ v y ≤ inner ℝ x y)

theorem rigid_equal_prices_tie {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {i j : α} (hij : i ≠ j) (hrigid : RigidPair f i j)
    (y : EuclideanSpace ℝ α) (hy : y i = y j) : TiedMinimum f y := by
  obtain ⟨rank, hrank, hadj, hsort⟩ := exists_sorted_adjacent y hij hy
  have hprice (a : α) : y (Equiv.swap i j a) = y a := by
    by_cases hai : a = i
    · subst a; simpa using hy.symm
    by_cases haj : a = j
    · subst a; simpa using hy
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
  have hsort' : ∀ a b, swapRank rank i j a < swapRank rank i j b → y a ≤ y b := by
    intro a b hab
    have h := hsort (Equiv.swap i j a) (Equiv.swap i j b) hab
    simpa only [hprice] using h
  obtain ⟨hu, hminu⟩ := greedy_minimizes hf h0 hrank y hsort
  obtain ⟨hv, hminv⟩ := greedy_minimizes hf h0 (swapRank_injective hrank i j) y hsort'
  have hd := hrigid (orderPrefix rank i) (by simp [orderPrefix])
    (by simp [orderPrefix, not_lt.mpr hadj.1.le])
  exact ⟨_, _, hu, hv, adjacent_distinct hrank hadj hd.ne', hminu, hminv⟩

/-- Any actual affine minimum containing the two prescribed
adjacent greedy vertices has a tied oracle over the entire base polytope. -/
theorem adjacent_corral_tie {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {rank : α → ℕ} (hrank : Function.Injective rank) {i j : α}
    (hadj : Adjacent rank i j) (hrigid : RigidPair f i j)
    {C : Set (EuclideanSpace ℝ α)} {y : EuclideanSpace ℝ α}
    (hy : y ∈ affineSpan ℝ C) (hmin : ∀ z ∈ affineSpan ℝ C, ‖y‖ ≤ ‖z‖)
    (hu : greedyVertex f rank ∈ C) (hv : greedyVertex f (swapRank rank i j) ∈ C) :
    greedyVertex f rank - greedyVertex f (swapRank rank i j) =
      defect f i j (orderPrefix rank i) • rootVector i j ∧
    y i = y j ∧ TiedMinimum f y := by
  have hdiff := adjacent_difference f hrank hadj
  have horth := affine_minimum_difference hy hmin hu hv
  rw [hdiff, inner_smul_right, inner_root] at horth
  have hd := hrigid (orderPrefix rank i) (by simp [orderPrefix])
    (by simp [orderPrefix, not_lt.mpr hadj.1.le])
  have heq : y i = y j := sub_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left hd.ne')
  have hij : i ≠ j := by intro h; subst j; exact (lt_irrefl _ hadj.1)
  exact ⟨hdiff, heq, rigid_equal_prices_tie hf h0 hij hrigid y heq⟩

end
end SPLP.Submodular
