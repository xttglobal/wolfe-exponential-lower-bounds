/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarRun
import SPLP.GreedyOrder

namespace SPLP.Star
noncomputable section
open Counter

def edgeValue (c : ℝ) {b : ℕ} (S : Finset (Option (Fin (b + 1)))) (j : Fin (b + 1)) : ℝ :=
  if none ∈ S then (if some j ∈ S then 0 else 1) else if some j ∈ S then c ^ (j.val + 1) else 0

/-- The sum of the normalized two-element functions on the edges of the star. -/
def setFunction (c : ℝ) (b : ℕ) (S : Finset (Option (Fin (b + 1)))) : ℝ :=
  ∑ j, edgeValue c S j

@[simp] theorem setFunction_empty (c : ℝ) (b : ℕ) : setFunction c b ∅ = 0 := by
  simp [setFunction, edgeValue]

@[simp] theorem setFunction_univ (c : ℝ) (b : ℕ) : setFunction c b Finset.univ = 0 := by
  simp [setFunction, edgeValue]

@[simp] theorem setFunction_singleton_leaf (c : ℝ) (b : ℕ) (j : Fin (b + 1)) :
    setFunction c b {some j} = c ^ (j.val + 1) := by
  simp [setFunction, edgeValue]

@[simp] theorem setFunction_complement_leaf (c : ℝ) (b : ℕ) (j : Fin (b + 1)) :
    setFunction c b (Finset.univ \ {some j}) = 1 := by
  simp [setFunction, edgeValue]

theorem setFunction_nonneg {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (S : Finset (Option (Fin (b + 1)))) : 0 ≤ setFunction c b S := by
  apply Finset.sum_nonneg
  intro j _
  dsimp [edgeValue]
  split_ifs <;> positivity

theorem setFunction_submodular {c : ℝ} (hc : 0 ≤ c) (b : ℕ)
    (S T : Finset (Option (Fin (b + 1)))) :
    setFunction c b (S ∪ T) + setFunction c b (S ∩ T) ≤ setFunction c b S + setFunction c b T := by
  unfold setFunction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp := pow_nonneg hc (j.val + 1)
  by_cases haS : none ∈ S <;> by_cases hbS : some j ∈ S <;>
    by_cases haT : none ∈ T <;> by_cases hbT : some j ∈ T <;>
    simp [edgeValue, haS, hbS, haT, hbT] <;> linarith

theorem embedding_subset_sum (s : EuclideanSpace ℝ (Fin (b + 1)))
    (S : Finset (Option (Fin (b + 1)))) :
    (∑ i ∈ S, embedding s i) =
      ∑ j, ((if none ∈ S then s j else 0) - (if some j ∈ S then s j else 0)) := by
  have h : (∑ i, if i ∈ S then embedding s i else 0) = ∑ i ∈ S, embedding s i := by simp
  rw [← h, Fintype.sum_option, Finset.sum_sub_distrib]
  have hneg : (∑ j, if some j ∈ S then -s j else 0) = -(∑ j, if some j ∈ S then s j else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  by_cases hn : none ∈ S <;> simp [embedding, total, hn, hneg, sub_eq_add_neg]

/-- Recover the star generator coefficients directly from the subset
inequalities: singleton leaves and their complements supply both bounds. -/
theorem basePolytope_eq_box_image (c : ℝ) (b : ℕ) :
    basePolytope (setFunction c b) = embedding '' box c b := by
  ext x
  constructor
  · rintro ⟨htotal, hsubset⟩
    let s : EuclideanSpace ℝ (Fin (b + 1)) := WithLp.toLp 2 (fun j => -x (some j))
    have hs : s ∈ box c b := by
      intro j
      have hu := hsubset {some j}
      have hl := hsubset (Finset.univ \ {some j})
      have hsplit : (∑ i ∈ Finset.univ \ {some j}, x i) = -x (some j) := by
        have hh := Finset.sum_sdiff (f := fun i => x i) (Finset.subset_univ ({some j} : Finset _))
        simp only [Finset.sum_singleton] at hh
        simp only [setFunction_univ] at htotal
        linarith
      rw [hsplit, setFunction_complement_leaf] at hl
      simp only [Finset.sum_singleton, setFunction_singleton_leaf] at hu
      change 1 - widths c b j ≤ -x (some j) ∧ -x (some j) ≤ 1
      simp only [widths, width] at *
      exact ⟨by linarith, hl⟩
    refine ⟨s, hs, ?_⟩
    ext i
    cases i with
    | none =>
      simp only [setFunction_univ, Fintype.sum_option] at htotal
      change (∑ j, -x (some j)) = x none
      rw [Finset.sum_neg_distrib]
      linarith
    | some j => change -(-x (some j)) = x (some j); ring
  · rintro ⟨s, hs, rfl⟩
    constructor
    · simp [Fintype.sum_option, embedding, total, Finset.sum_neg_distrib]
    · intro S
      rw [embedding_subset_sum]
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hl, hu⟩ := hs j
      simp only [widths, width] at hl
      dsimp [edgeValue]
      split_ifs <;> simp_all
      linarith

theorem zero_mem_basePolytope {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (0 : Space (Fin (b + 1))) ∈ basePolytope (setFunction c b) := by
  constructor
  · simp
  · intro S
    simpa using setFunction_nonneg hc b S

end
end SPLP.Star
