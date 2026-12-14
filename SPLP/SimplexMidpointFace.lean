/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BaseRootPerturbation

/-! An elementary simplex-face argument using only unique barycentric
coordinates. Symmetric feasible movements of an edge midpoint stay on its line. -/
namespace SPLP
noncomputable section
open scoped Classical
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ] [DecidableEq κ]

theorem convexHull_range_weights {p : κ → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w : κ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i) = x := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hs, hp⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hp
  let W : κ → ℝ := fun i => if i ∈ s then w i else 0
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simpa [W, hi] using hw i hi
    · simp [W, hi]
  · simpa [W] using hs
  · simpa [W, ite_smul] using hp

/-- The average of two points in a simplex lies in a specified edge's
relative interior only if both points lie on that edge's affine line. -/
theorem simplex_midpoint_line {p : κ → E} (hp : AffineIndependent ℝ p)
    {a b : κ} (hab : a ≠ b) {u v : E}
    (hu : u ∈ convexHull ℝ (Set.range p)) (hv : v ∈ convexHull ℝ (Set.range p))
    (hc : (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • (p a + p b)) :
    ∃ t : ℝ, u - (1 / 2 : ℝ) • (p a + p b) = t • (p a - p b) := by
  obtain ⟨A, hA, hsA, hpA⟩ := convexHull_range_weights hu
  obtain ⟨B, hB, hsB, hpB⟩ := convexHull_range_weights hv
  let M : κ → ℝ := fun i => (A i + B i) / 2
  let Z : κ → ℝ := fun i => (if i = a then 1 / 2 else 0) + if i = b then 1 / 2 else 0
  have hsM : ∑ i, M i = 1 := by simp [M, ← Finset.sum_div, Finset.sum_add_distrib, hsA, hsB]
  have hsZ : ∑ i, Z i = 1 := by norm_num [Z, Finset.sum_add_distrib]
  have hpM : (∑ i, M i • p i) = (1 / 2 : ℝ) • (u + v) := by
    rw [← hpA, ← hpB, smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [M]
    module
  have hpZ : (∑ i, Z i • p i) = (1 / 2 : ℝ) • (p a + p b) := by
    simp [Z, add_smul, Finset.sum_add_distrib, ite_smul, smul_add]
  have he : ∀ i, M i = Z i := fun i =>
    hp.eq_of_sum_eq_sum (hsM.trans hsZ.symm) (hpM.trans (hc.trans hpZ.symm)) i (Finset.mem_univ _)
  have hzero (i : κ) (hia : i ≠ a) (hib : i ≠ b) : A i = 0 := by
    have h := he i
    simp [M, Z, hia, hib] at h
    linarith [hA i, hB i]
  have hsum : A a + A b = 1 := by
    calc
      _ = ∑ i ∈ ({a, b} : Finset κ), A i := by simp [hab]
      _ = ∑ i, A i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        have hn : i ≠ a ∧ i ≠ b := by simpa using hi
        exact hzero i hn.1 hn.2)
      _ = 1 := hsA
  have hpoint : A a • p a + A b • p b = u := by
    calc
      _ = ∑ i ∈ ({a, b} : Finset κ), A i • p i := by simp [hab]
      _ = ∑ i, A i • p i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        have hn : i ≠ a ∧ i ≠ b := by simpa using hi
        rw [hzero i hn.1 hn.2, zero_smul])
      _ = u := hpA
  refine ⟨A a - 1 / 2, ?_⟩
  rw [← hpoint, show A b = 1 - A a by linarith]
  module

end
end SPLP
