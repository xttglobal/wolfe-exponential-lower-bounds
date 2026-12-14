/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMemoryCounterexample
import SPLP.MatchingFixedWord

namespace SPLP.MatchingWindow.MemoryWitness
noncomputable section
open scoped Classical
open Window.MemoryWitness

/-- One literal total order realizing u,u,l,u,l,u on the six matching pairs. -/
def tie : Fin 6 ⊕ Fin 6 → ℕ :=
  Sum.elim ![0, 2, 5, 6, 9, 10] ![1, 3, 4, 7, 8, 11]

theorem tie_injective : Function.Injective tie := by decide

theorem tie_word : orderWord tie = word := by
  funext j
  by_cases h : j < 6
  · interval_cases j <;> decide
  · have h2 : j ≠ 2 := by omega
    have h4 : j ≠ 4 := by omega
    simp [orderWord, word, h, h2, h4]

/-- An explicit matching-base execution whose tenth point fails the necessary
optimality inequality for its own generated history. The order, actual run,
and previously generated improving vertex are all supplied. -/
theorem matching_memory_counterexample :
    ∃ (N : ℕ) (run : WolfeRun (orderOracle 10 6 tie) (start 10 6) N),
      10 < N ∧
      ¬ (run.point 10 ∈ convexHull ℝ (history (orderOracle 10 6 tie) run.point 10) ∧
        ∀ z ∈ convexHull ℝ (history (orderOracle 10 6 tie) run.point 10),
          ‖run.point 10‖ ≤ ‖z‖) := by
  obtain ⟨boxRun⟩ := (Window.fixed_word_execution (le_refl (10 : ℝ)) 6 word).1
  have hc : (0 : ℝ) ≤ 10 := by norm_num
  have conjugacy (x : EuclideanSpace ℝ (Fin 6)) :
      orderOracle 10 6 tie (embed 6 x) = embed 6 (Window.fixedTieOracle 10 6 word x) := by
    simpa only [tie_word] using orderOracle_conjugacy hc 6 tie tie_injective x
  let run := (Block.transfer (0 : Fin 6 → ℝ)).mapRun conjugacy boxRun
  have ho := Window.fixedTieOracle_linopt (le_refl (10 : ℝ)) 6 word
  have hw := Window.fixedTieOracle_respects (le_refl (10 : ℝ)) 6 word
  refine ⟨_, run, (actual_state ho hw boxRun).1, ?_⟩
  rintro ⟨hmem, hmin⟩
  have hv : vertex 10 6 Finset.univ ∈ history (orderOracle 10 6 tie) run.point 10 := by
    right
    refine ⟨0, by decide, ?_⟩
    change orderOracle 10 6 tie (embed 6 (boxRun.point 0)) = _
    rw [boxRun.initial, conjugacy, first_vertex hw]
    rfl
  have hcert := FullCorrection.certificate_of_minimum hmem hmin _ hv
  change ‖embed 6 (boxRun.point 10)‖ ^ 2 ≤
    inner ℝ (embed 6 (Window.boxVertices 10 6 Finset.univ)) (embed 6 (boxRun.point 10)) at hcert
  rw [embed_norm_sq, embed_inner] at hcert
  have himp := old_vertex_improves ho hw boxRun
  linarith

end
end SPLP.MatchingWindow.MemoryWitness
