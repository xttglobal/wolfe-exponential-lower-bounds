/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowNaturalDuration
import SPLP.MatchingWindowGeometry
import SPLP.SubmodularGreedy

namespace SPLP.MatchingWindow
noncomputable section
open scoped Classical

/-- Sorted marginal-chain greedy oracle for every injective tie order. -/
def orderOracle (c : ℝ) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ) (y : Space k) : Space k :=
  greedyVertex (setFunction c k) (Block.sortedRank y tie)

def orderWord {k : ℕ} (tie : Fin k ⊕ Fin k → ℕ) (j : ℕ) : Bool :=
  if h : j < k then decide (tie (.inr ⟨j, h⟩) < tie (.inl ⟨j, h⟩)) else false

@[simp] theorem orderWord_at {k : ℕ} (tie : Fin k ⊕ Fin k → ℕ) (j : Fin k) :
    orderWord tie j.val = decide (tie (.inr j) < tie (.inl j)) := by
  simp [orderWord, j.isLt]

theorem orderOracle_minimizes {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ)
    (ht : Function.Injective tie) (y : Space k) :
    orderOracle c k tie y ∈ basePolytope (setFunction c k) ∧
      ∀ z ∈ basePolytope (setFunction c k), inner ℝ (orderOracle c k tie y) y ≤ inner ℝ z y := by
  apply Submodular.greedy_minimizes (setFunction_submodular hc k)
    (by simp [setFunction, Block.setFunction, Block.value]) (Block.sortedRank_injective y tie ht)
  intro i j hij
  rcases (Block.sortedRank_sorted y tie ht i j).mp hij with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- Every relative pair orientation induces exactly its Boolean zero-price
choice; arbitrary interleavings between different pairs have no effect. -/
theorem orderOracle_box (c : ℝ) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ) (ht : Function.Injective tie) :
    boxOracle k (orderOracle c k tie) = Window.fixedTieOracle c k (orderWord tie) := by
  funext x
  change Block.coordinates 0 (greedyVertex (Block.setFunction 1 (fun j : Fin k => c ^ (j.val + 1)) 0)
    (Block.sortedRank (embed k x) tie)) = _
  rw [Block.greedy_eq_embedding _ _ _ _ (Block.sortedRank_injective _ tie ht), Block.coordinates_embedding]
  ext j
  have hpair : Block.sortedRank (embed k x) tie (.inr j) < Block.sortedRank (embed k x) tie (.inl j) ↔
      0 < x j ∨ (x j = 0 ∧ tie (.inr j) < tie (.inl j)) := by
    rw [Block.sortedRank_sorted _ tie ht]
    simp only [embed, Block.embedding_inl, Block.embedding_inr, Pi.zero_apply, zero_div, add_zero]
    constructor
    · rintro (h | ⟨h, hh⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hh⟩
    · rintro (h | ⟨h, hh⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hh⟩
  change (if Block.sortedRank (embed k x) tie (.inr j) < Block.sortedRank (embed k x) tie (.inl j)
      then (0 : ℝ) / 2 - c ^ (j.val + 1) else 1 - 0 / 2) = _
  simp only [hpair, Window.fixedTieOracle, Window.boxVertices, Window.cubeVertex, PiLp.toLp_apply,
    Window.priceSupport, Finset.mem_filter, Finset.mem_univ, true_and, orderWord_at, decide_eq_true_eq]
  split_ifs <;> simp [Counter.width] <;> ring

theorem orderOracle_conjugacy {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ)
    (ht : Function.Injective tie) (x : EuclideanSpace ℝ (Fin k)) :
    orderOracle c k tie (embed k x) = embed k (Window.fixedTieOracle c k (orderWord tie) x) := by
  have hh := Block.coordinateOracle_correspondence (orderOracle c k tie)
    (fun y => (orderOracle_minimizes hc k tie ht y).1) x
  change orderOracle c k tie (embed k x) = embed k (boxOracle k (orderOracle c k tie) x) at hh
  rwa [orderOracle_box c k tie ht] at hh

def orderPullbackRun {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ)
    (ht : Function.Injective tie) {N : ℕ} (run : WolfeRun (orderOracle c k tie) (start c k) N) :
    WolfeRun (Window.fixedTieOracle c k (orderWord tie)) (Window.boxVertices c k ∅) N :=
  (Block.transfer (0 : Fin k → ℝ)).pullbackRun (coordinates k) (coordinates_embed k)
    (orderOracle_conjugacy hc k tie ht) run

theorem order_run_pointwise {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    (tie : Fin (k + 1) ⊕ Fin (k + 1) → ℕ) (ht : Function.Injective tie)
    {N : ℕ} (run : WolfeRun (orderOracle c (k + 1) tie) (start c (k + 1)) N) :
    N = 1 + ∑ j : Fin k, Window.phaseCost (orderWord tie) (k - j.val) j.val ∧
      1 + ∑ j : Fin k, 2 ^ Window.phaseCounting (orderWord tie) (k - j.val) j.val ≤ N :=
  Window.fixedTieOracle_pointwise hc k (orderWord tie) (orderPullbackRun (by linarith) (k + 1) tie ht run)

theorem order_run_exists {c : ℝ} (hc : 10 ≤ c) (k : ℕ) (tie : Fin k ⊕ Fin k → ℕ)
    (ht : Function.Injective tie) :
    Nonempty (WolfeRun (orderOracle c k tie) (start c k)
      (Window.remainingCalls (orderWord tie) k 0 Window.Rows.empty)) := by
  obtain ⟨run⟩ := (Window.fixed_word_execution hc k (orderWord tie)).1
  exact ⟨(Block.transfer (0 : Fin k → ℝ)).mapRun (orderOracle_conjugacy (by linarith) k tie ht) run⟩

end
end SPLP.MatchingWindow
