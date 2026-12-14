/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTerminal
import SPLP.AffineGramLift
import SPLP.SimplexMidpointFace
import SPLP.CounterCorralValidity

namespace SPLP.Counter
noncomputable section
open scoped Classical

def terminalDeficit (c : ℝ) (k : ℕ) : ℝ :=
  (1 + c)⁻¹ - ∑ j ∈ Finset.Icc 2 k, (1 + c ^ j)⁻¹

theorem terminalDeficit_eq_weight (c : ℝ) (b : ℕ) :
    terminalDeficit c (b + 1) = terminalWeights c b (some 0) := by
  have hi : ((Finset.univ.erase (0 : Fin (b + 1))).image (fun r => r.val + 1)) =
      Finset.Icc 2 (b + 1) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      have hr0 := (Finset.mem_erase.mp hr).1
      have hrval : r.val ≠ 0 := by simpa using hr0
      have hrlt := r.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hj
      obtain ⟨hj2, hjb⟩ := Finset.mem_Icc.mp hj
      let r : Fin (b + 1) := ⟨j - 1, by omega⟩
      refine Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro he
        have hh := congrArg Fin.val he
        dsimp [r] at hh
        omega
      · dsimp [r]
        omega
  rw [terminalWeights, if_pos rfl]
  change terminalDeficit c (b + 1) = (width c 1)⁻¹ -
    ∑ r ∈ Finset.univ.erase (0 : Fin (b + 1)), (width c (r.val + 1))⁻¹
  rw [sum_oneBased_indices (Finset.univ.erase (0 : Fin (b + 1))) (fun j => (width c j)⁻¹), hi]
  simp [terminalDeficit, width]

theorem terminalDeficit_two_four : terminalDeficit 2 4 < 0 := by
  norm_num [terminalDeficit, Finset.sum_Icc_succ_top]

theorem terminalDeficit_antitone {c : ℝ} (hc : 0 ≤ c) : Antitone (terminalDeficit c) := by
  intro k l hkl
  apply sub_le_sub_left
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hkl⟩
  · intro j _ _
    positivity

theorem terminalDeficit_two_neg {k : ℕ} (hk : 4 ≤ k) : terminalDeficit 2 k < 0 :=
  (terminalDeficit_antitone (by norm_num : (0 : ℝ) ≤ 2) hk).trans_lt terminalDeficit_two_four

theorem terminalWeights_positive_iff {c : ℝ} (hc : 0 < c) (b : ℕ) :
    (∀ i, 0 < terminalWeights c b i) ↔ 0 < terminalDeficit c (b + 1) := by
  rw [terminalDeficit_eq_weight]
  constructor
  · intro h
    exact h (some 0)
  · intro h i
    cases i with
    | none =>
      change 0 < 1 - (widths c b 0)⁻¹
      have hd : 1 < widths c b 0 := by simp [widths, width]; exact hc
      have hi := (inv_lt_one₀ (lt_trans zero_lt_one hd)).mpr hd
      linarith
    | some j =>
      by_cases hj : j = 0
      · subst j
        exact h
      · simp only [terminalWeights, if_neg hj]
        exact inv_pos.mpr (width_pos hc.le _)

/-- The terminal affine coefficients and point make sense also for c=2;
only their positivity fails. -/
theorem terminal_combination_nonnegative_parameter {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (∑ i, terminalWeights c b i • terminalVertices c b i) = 0 := by
  ext r
  simp only [Fintype.sum_option, terminalVertices, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, PiLp.zero_apply]
  simp only [vertex, Finset.notMem_empty, if_false, sub_zero]
  change terminalWeights c b none * 1 +
    (∑ j, terminalWeights c b (some j) * (1 - if r ∈ ({0, j} : Finset _) then widths c b r else 0)) = 0
  have heq : (∑ j : Fin (b + 1), terminalWeights c b (some j) *
      (if r ∈ ({0, j} : Finset _) then widths c b r else 0)) =
      widths c b r * (widths c b r)⁻¹ := by
    rw [← terminalWeights_lowering c b r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, heq, terminalWeights_some_sum,
    mul_inv_cancel₀ (show widths c b r ≠ 0 from (width_pos hc (r.val + 1)).ne')]
  simp [terminalWeights]

theorem terminal_gram_singular {c : ℝ} (hc : 0 ≤ c) (b : ℕ) :
    (Matrix.gram ℝ (terminalVertices c b)).det = 0 :=
  Lift.gram_singular_of_origin _ _ (terminalWeights_sum c b) (terminal_combination_nonnegative_parameter hc b)

theorem terminal_two_not_convex {b : ℕ} (hb : 3 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin (b + 1))) ∉ convexHull ℝ (Set.range (terminalVertices 2 b)) := by
  intro hz
  obtain ⟨w, hw, hs, hp⟩ := convexHull_range_weights hz
  have hI : AffineIndependent ℝ (terminalVertices 2 b) := by
    rw [terminalVertices_eq_indexed]
    exact indexedCorral_affineIndependent (by norm_num) b 0
  have he := hI.eq_of_sum_eq_sum (hs.trans (terminalWeights_sum 2 b).symm)
    (hp.trans (terminal_combination_nonnegative_parameter (by norm_num : (0 : ℝ) ≤ 2) b).symm)
    (some 0) (Finset.mem_univ _)
  have hn := terminalDeficit_two_neg (show 4 ≤ b + 1 by omega)
  rw [terminalDeficit_eq_weight] at hn
  linarith [hw (some 0)]

theorem terminal_two_not_corral {b : ℕ} (hb : 3 ≤ b)
    (y : EuclideanSpace ℝ (Fin (b + 1))) :
    ¬IsCorralAt (Set.range (terminalVertices 2 b)) y := by
  rintro ⟨ι, hι, p, w, hr, _, hw, hs, hp, _, hmin, _⟩
  have hz : (0 : EuclideanSpace ℝ (Fin (b + 1))) ∈
      affineSpan ℝ (Set.range (terminalVertices 2 b)) := by
    have hh := weightedPoint_mem_affineSpan (p := terminalVertices 2 b)
      (A := Finset.univ) (terminalWeights_sum 2 b)
    simpa only [weightedPoint, maintainedSet_univ,
      terminal_combination_nonnegative_parameter (by norm_num : (0 : ℝ) ≤ 2)] using hh
  have hy : y = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hmin 0 hz) (norm_nonneg y))
  apply terminal_two_not_convex hb
  rw [← hy, ← hr]
  exact mem_convexHull_of_exists_fintype w p (fun i => (hw i).le) hs
    (fun i => Set.mem_range_self i) hp

end
end SPLP.Counter
