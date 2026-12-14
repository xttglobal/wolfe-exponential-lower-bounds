/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.MatchingBase
import SPLP.BlockVertices

/-! Full matching counter theorem, including the concrete submodular base,
all allowed order-based greedy oracles, and the terminal corral and weights. -/

namespace SPLP.Matching
noncomputable section
open Counter

theorem vertex_extreme {c : ℝ} (hc : 0 ≤ c) (b : ℕ) (S : Finset (Fin (b + 1))) :
    pointMap b (vertex (widths c b) S) ∈ (basePolytope (setFunction c b)).extremePoints ℝ := by
  rw [setFunction, Block.basePolytope_extremePoints _ _ _ (by
    intro j
    change 0 ≤ 1 + c ^ (j.val + 1)
    positivity)]
  refine ⟨vertex (widths c b) S, ?_, rfl⟩
  intro j
  change (1 - if j ∈ S then widths c b j else 0) = 0 / 2 - c ^ (j.val + 1) ∨
    (1 - if j ∈ S then widths c b j else 0) = 1 - 0 / 2
  by_cases hj : j ∈ S <;> simp [hj, widths, width]

/-- The binary supports enumerate exactly all lower-first-coordinate vertices. -/
theorem entering_range (b : ℕ) :
    entering b '' Set.Iio (2 ^ b) = {S : Finset (Fin (b + 1)) | 0 ∈ S} := by
  ext S
  constructor
  · rintro ⟨t, _, rfl⟩
    simp [entering]
  · intro hS
    exact ⟨supportWord b S, supportWord_lt b S, entering_supportWord S hS⟩

def terminalVertices (c : ℝ) (b : ℕ) : Option (Fin (b + 1)) → Space b :=
  pointMap b ∘ Counter.terminalVertices c b

theorem terminal_affineIndependent {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    AffineIndependent ℝ (terminalVertices c b) :=
  (Counter.terminal_affineIndependent hc b).map' (pointMap b) (Block.transfer 0).injective

theorem terminal_weights_combination {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    (∑ i, terminalWeights c b i • terminalVertices c b i) = 0 := by
  have h := (Block.transfer (0 : Fin (b + 1) → ℝ)).weightedPoint
    (Counter.terminalVertices c b) Finset.univ (terminalWeights c b) (terminalWeights_sum c b)
  change (∑ i, terminalWeights c b i • terminalVertices c b i) =
    pointMap b (∑ i, terminalWeights c b i • Counter.terminalVertices c b i) at h
  rw [Counter.terminalWeights_combination hc b, pointMap_zero] at h
  exact h

theorem terminal_weights_unique {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (w : Option (Fin (b + 1)) → ℝ) (hs : ∑ i, w i = 1)
    (hp : ∑ i, w i • terminalVertices c b i = 0) : w = terminalWeights c b := by
  funext i
  exact (terminal_affineIndependent hc b).eq_of_sum_eq_sum
    (hs.trans (terminalWeights_sum c b).symm)
    (hp.trans (terminal_weights_combination hc b).symm) i (Finset.mem_univ _)

theorem terminal_start_weight {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    terminalWeights c b none = c / (1 + c) := by
  have hd : (1 + c) ≠ 0 := by linarith
  simp only [terminalWeights, widths, width, Fin.val_zero, zero_add, pow_one]
  field_simp
  ring

/-- Theorem `thm:counter`. The basis is the literal subset-inequality
base polytope; the oracle is defined by sorted greedy marginal chains. -/
theorem matching_counter {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (tie : (Fin (b + 1) ⊕ Fin (b + 1)) → ℕ)
    (hinj : Function.Injective tie) (htie : ∀ j, tie (.inr j) < tie (.inl j)) :
    pointMap b (vertex (widths c b) ∅) ∈ (basePolytope (setFunction c b)).extremePoints ℝ ∧
    (∀ y, orderOracle c b tie y ∈ basePolytope (setFunction c b) ∧
      ∀ z ∈ basePolytope (setFunction c b), inner ℝ (orderOracle c b tie y) y ≤ inner ℝ z y) ∧
    Nonempty (WolfeRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (orderOracle c b tie) (pointMap b (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ t < N, orderOracle c b tie (run.point t) = pointMap b (vertex (widths c b) (entering b t))) ∧
      (∀ m ≤ N, run.point m = pointMap b (closedPoint c b m) ∧ run.corral m = pointMap b '' corralSet c b m) ∧
      run.point N = 0 ∧ run.corral N = Set.range (terminalVertices c b) ∧
      (run.corral N).ncard = b + 2 ∧
      (∀ i, 0 < terminalWeights c b i) ∧ (∑ i, terminalWeights c b i = 1) ∧
      (∑ i, terminalWeights c b i • terminalVertices c b i = run.point N) ∧
      (∀ w, (∑ i, w i = 1) → (∑ i, w i • terminalVertices c b i = run.point N) →
        w = terminalWeights c b) := by
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨hex, hrun⟩ := orderBased_wolfe_exact hc b tie hinj htie
  refine ⟨vertex_extreme hc0 b ∅, orderOracle_minimizes hc0 b tie hinj htie, hex, ?_⟩
  intro N run
  obtain ⟨hN, hp, _, hz⟩ := hrun N run
  have hC : run.corral N = Set.range (terminalVertices c b) := by
    rw [(hp N le_rfl).2, hN, terminalVertices, Set.range_comp]
    congr 1
    exact (Counter.terminalCorral_range c b).symm
  refine ⟨hN, ?_, hp, hz, hC, ?_, terminalWeights_pos hc b, terminalWeights_sum c b, ?_, ?_⟩
  · intro t ht
    rw [(hp t ht.le).1, orderOracle_eq c b tie hinj htie, oracle_pointMap,
      closedPoint_oracle hc (by omega)]
  · rw [hC, Set.ncard_range_of_injective (terminal_affineIndependent hc b).injective,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  · rw [hz]
    exact terminal_weights_combination hc b
  · intro w hs hw
    rw [hz] at hw
    exact terminal_weights_unique hc b w hs hw

end
end SPLP.Matching
