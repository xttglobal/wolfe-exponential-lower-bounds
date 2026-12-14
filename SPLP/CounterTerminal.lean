/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCoefficients

namespace SPLP.Counter
noncomputable section

def terminalVertices (c : ℝ) (b : ℕ) : Option (Fin (b + 1)) → EuclideanSpace ℝ (Fin (b + 1))
  | none => vertex (widths c b) ∅
  | some j => vertex (widths c b) {0, j}

def terminalWeights (c : ℝ) (b : ℕ) : Option (Fin (b + 1)) → ℝ
  | none => 1 - (widths c b 0)⁻¹
  | some j => if j = 0 then (widths c b 0)⁻¹ -
      ∑ r ∈ Finset.univ.erase (0 : Fin (b + 1)), (widths c b r)⁻¹
    else (widths c b j)⁻¹

theorem terminal_tail_lt {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (∑ r ∈ Finset.univ.erase (0 : Fin (b + 1)), (widths c b r)⁻¹) <
      (widths c b 0)⁻¹ := by
  unfold widths
  rw [sum_oneBased_indices _ (fun j => (width c j)⁻¹)]
  apply lt_trans ?_ (tail_bound_lt_inv_width hc (r := 1) (by omega))
  simpa using reciprocal_width_power_sum_lt_of_gt (show 1 < c by linarith) 1
    (show 0 < (1 : ℕ) by omega)
    ((Finset.univ.erase (0 : Fin (b + 1))).image (fun r => r.val + 1)) (by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      have hr0 := (Finset.mem_erase.mp hr).1
      have : r.val ≠ 0 := by simpa using hr0
      omega)

theorem terminalWeights_pos {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (i : Option (Fin (b + 1))) : 0 < terminalWeights c b i := by
  have hd (r : Fin (b + 1)) : 0 < widths c b r := width_pos (by linarith) _
  cases i with
  | none =>
    simp only [terminalWeights]
    have : 1 < widths c b 0 := by simp [widths, width]; linarith
    have := (inv_lt_one₀ (hd 0)).mpr this
    linarith
  | some j =>
    simp only [terminalWeights]
    split_ifs
    · exact sub_pos.mpr (terminal_tail_lt hc b)
    · exact inv_pos.mpr (hd j)

theorem terminalWeights_some_sum (c : ℝ) (b : ℕ) :
    (∑ j : Fin (b + 1), terminalWeights c b (some j)) = (widths c b 0)⁻¹ := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (b + 1)))]
  have hs : (∑ j ∈ Finset.univ.erase (0 : Fin (b + 1)), terminalWeights c b (some j)) =
      ∑ j ∈ Finset.univ.erase (0 : Fin (b + 1)), (widths c b j)⁻¹ := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [terminalWeights, (Finset.mem_erase.mp hj).1]
  rw [hs]
  simp [terminalWeights]

theorem terminalWeights_sum (c : ℝ) (b : ℕ) :
    (∑ i, terminalWeights c b i) = 1 := by
  rw [Fintype.sum_option, terminalWeights_some_sum]
  simp [terminalWeights]

theorem terminalWeights_lowering (c : ℝ) (b : ℕ) (r : Fin (b + 1)) :
    (∑ j : Fin (b + 1), if r ∈ ({0, j} : Finset _) then terminalWeights c b (some j) else 0) =
      (widths c b r)⁻¹ := by
  by_cases hr : r = 0
  · subst r
    simpa using terminalWeights_some_sum c b
  · simp [Finset.mem_insert, Finset.mem_singleton, hr, terminalWeights]

theorem terminalWeights_combination {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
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
    mul_inv_cancel₀ (show widths c b r ≠ 0 from (width_pos (show 0 ≤ c by linarith) (r.val + 1)).ne')]
  simp [terminalWeights]

theorem terminal_mem_corral {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (b + 1))) ∈ convexHull ℝ (Set.range (terminalVertices c b)) := by
  exact mem_convexHull_of_exists_fintype (terminalWeights c b) (terminalVertices c b)
    (fun i => (terminalWeights_pos hc b i).le) (terminalWeights_sum c b)
    (fun i => Set.mem_range_self i) (terminalWeights_combination hc b)

theorem terminalVertices_eq_indexed (c : ℝ) (b : ℕ) :
    terminalVertices c b = indexedCorralVertices c b 0 := by
  funext i
  cases i <;> simp [terminalVertices, indexedCorralVertices, corralSupport, previousOne, ones, show (⊥ : Fin (b + 1)) = 0 from rfl, Finset.pair_comm]

theorem terminal_affineIndependent {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    AffineIndependent ℝ (terminalVertices c b) := by
  rw [terminalVertices_eq_indexed]
  exact indexedCorral_affineIndependent (by linarith) b 0

theorem terminalCorral_range (c : ℝ) (b : ℕ) :
    Set.range (terminalVertices c b) =
      vertex (widths c b) '' (↑(corralFamily b (2 ^ b)) : Set (Finset (Fin (b + 1)))) := by
  ext v
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, corralFamily, if_true,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact ⟨∅, Or.inl rfl, rfl⟩
    · exact ⟨{0, j}, Or.inr ⟨j, rfl⟩, rfl⟩
  · rintro ⟨S, rfl | ⟨j, rfl⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some j, rfl⟩

end
end SPLP.Counter
