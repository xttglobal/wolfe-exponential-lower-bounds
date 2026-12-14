/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterTerminal

namespace SPLP.Counter
noncomputable section

/-- The next one-bit coordinate, with the manuscript's final sentinel `k+1`
expressed in zero-based coordinates as `b+1`. -/
def nextOne (b m : ℕ) (j : Fin (b + 1)) : ℕ :=
  (insert (b + 1) (((ones b m).filter (j < ·)).image Fin.val)).min' (by simp)

theorem lt_nextOne_iff (b m : ℕ) (j r : Fin (b + 1)) :
    r.val < nextOne b m j ↔ ∀ β ∈ ones b m, j < β → r < β := by
  unfold nextOne
  rw [Finset.lt_min'_iff]
  constructor
  · intro h β hβ hjβ
    exact h β.val (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨β, Finset.mem_filter.mpr ⟨hβ, hjβ⟩, rfl⟩))
  · intro h i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact r.isLt
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hi
      exact h β (Finset.mem_filter.mp hβ).1 (Finset.mem_filter.mp hβ).2

theorem previousOne_fiber_iff {b m : ℕ} {j r : Fin (b + 1)} (hj : j ∈ ones b m) :
    previousOne b m r = j ↔ j ≤ r ∧ r.val < nextOne b m j := by
  rw [lt_nextOne_iff]
  constructor
  · intro h
    refine ⟨by rw [← h]; exact previousOne_le b m r, ?_⟩
    intro β hβ hjβ
    by_contra hn
    have hβp : β ≤ previousOne b m r :=
      Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hβ, le_of_not_gt hn⟩)
    rw [h] at hβp
    exact (not_le_of_gt hjβ) hβp
  · rintro ⟨hjr, hnext⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro β hβ
      obtain ⟨hβB, hβr⟩ := Finset.mem_filter.mp hβ
      by_contra hn
      exact (not_lt_of_ge hβr) (hnext β hβB (lt_of_not_ge hn))
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hj, hjr⟩)

/-- The predecessor fiber used by the formal coefficients is exactly the open
successor interval printed in the manuscript, not an extra assumption. -/
theorem zeroBlock_interval {b m : ℕ} (hm : m < 2 ^ b) {j : Fin (b + 1)}
    (hj : j ∈ ones b m) :
    zeroBlock b m j = (zeroBits b m).filter (fun r => j < r ∧ r.val < nextOne b m j) := by
  ext r
  simp only [zeroBlock, Finset.mem_filter]
  constructor
  · rintro ⟨hrC, hrG, hp⟩
    have hblock : r ∈ zeroBlock b m j := Finset.mem_filter.mpr ⟨hrC, hrG, hp⟩
    exact ⟨hrG, zeroBlock_gt hm hblock, ((previousOne_fiber_iff hj).mp hp).2⟩
  · rintro ⟨hrG, hjr, hrnext⟩
    have hjC := one_mem_corralIndices hm hj
    have hjq := (Finset.mem_filter.mp hjC).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hjq hjr.le⟩,
      hrG, (previousOne_fiber_iff hj).mpr ⟨hjr.le, hrnext⟩⟩

theorem coefficientTail_formula (c : ℝ) (b m r : ℕ) :
    coefficientTail c b m r = ∑ β ∈ (bitSet b m).filter (r < ·),
      ((width c β)⁻¹ + kappa c (prefixLength b m) (bitSet b m) * ((width c β)^2)⁻¹) := by
  simp [coefficientTail, reciprocalSum, reciprocalSqSum, Finset.sum_add_distrib, Finset.mul_sum]

theorem oneCoefficient_formula (c : ℝ) {b m : ℕ} (hm : m < 2 ^ b)
    {j : Fin (b + 1)} (hj : j ∈ ones b m) :
    corralCoefficient c b m j = (widths c b j)⁻¹ +
      kappa c (prefixLength b m) (bitSet b m) * ((widths c b j)^2)⁻¹ -
      ∑ r ∈ (zeroBits b m).filter (fun r => j < r ∧ r.val < nextOne b m j),
        corralCoefficient c b m r := by
  rw [corralCoefficient, if_pos hj, oneCoefficient, zeroBlock_interval hm hj]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrB := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
  simp [corralCoefficient, hrB]

theorem activeWeights_unique {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    (w : Option {j : Fin (b + 1) // j ∈ corralIndices b m} → ℝ)
    (hs : ∑ i, w i = 1)
    (hp : ∑ i, w i • activeCorralVertices c b m i = closedPoint c b m) :
    w = activeWeights c b m := by
  funext i
  exact (activeCorral_affineIndependent (show 0 ≤ c by linarith) b m).eq_of_sum_eq_sum
    (hs.trans (activeWeights_sum c hm).symm)
    (hp.trans (activeWeights_combination hc hm).symm) i (Finset.mem_univ _)

theorem terminalWeights_unique {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (w : Option (Fin (b + 1)) → ℝ) (hs : ∑ i, w i = 1)
    (hp : ∑ i, w i • terminalVertices c b i = 0) : w = terminalWeights c b := by
  funext i
  exact (terminal_affineIndependent hc b).eq_of_sum_eq_sum
    (hs.trans (terminalWeights_sum c b).symm)
    (hp.trans (terminalWeights_combination hc b).symm) i (Finset.mem_univ _)

/-- Lemma `lem:cpcoeff`, nonterminal part: the unique barycentric
weights are the explicit formulas, with one-bit blocks exactly the printed
successor intervals. Terminal weights and their uniqueness are provided by
`terminalWeights_combination` and `terminalWeights_unique`. -/
theorem counter_coefficients {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    (∑ i, activeWeights c b m i = 1) ∧
    (∑ i, activeWeights c b m i • activeCorralVertices c b m i = closedPoint c b m) ∧
    (∀ w, (∑ i, w i = 1) →
      (∑ i, w i • activeCorralVertices c b m i = closedPoint c b m) → w = activeWeights c b m) ∧
    (∀ r ∉ ones b m, corralCoefficient c b m r = (widths c b r)⁻¹ - coefficientTail c b m (r.val + 1)) ∧
    (∀ j ∈ ones b m, corralCoefficient c b m j = (widths c b j)⁻¹ +
      kappa c (prefixLength b m) (bitSet b m) * ((widths c b j)^2)⁻¹ -
      ∑ r ∈ (zeroBits b m).filter (fun r => j < r ∧ r.val < nextOne b m j),
        corralCoefficient c b m r) ∧
    activeWeights c b m none = 1 - totalWeight c (prefixLength b m) (bitSet b m) := by
  refine ⟨activeWeights_sum c hm, activeWeights_combination hc hm,
    activeWeights_unique hc hm, ?_, fun _ hj => oneCoefficient_formula c hm hj, rfl⟩
  intro r hr
  simp [corralCoefficient, hr, zeroCoefficient]

end
end SPLP.Counter
