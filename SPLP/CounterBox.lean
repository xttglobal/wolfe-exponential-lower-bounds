/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterSchedule
import SPLP.CounterOutputWeights

/-! The full box proposition `prop:cpbox`. Here `k = b + 1` and
coordinate `j` represents manuscript coordinate `j + 1`.
The real parameter range `3 ≤ c` includes every printed integer instance. -/

namespace SPLP.Counter
noncomputable section
open scoped Classical

/-- Every clause of the printed box proposition, for every legal completed
Wolfe execution. The terminal weights are the explicit `terminalWeights`
formula, and uniqueness identifies the actual coefficients with that formula.
The exact deleted support and one/two-projection schedule are asserted in
physical vertex coordinates. -/
theorem wolfe_box_proposition {c : ℝ} (hc : 3 ≤ c) (b : ℕ) :
    Nonempty (WolfeRun (boxOracle c b) (vertex (widths c b) ∅) (2 ^ b)) ∧
    ∀ N (run : WolfeRun (boxOracle c b) (vertex (widths c b) ∅) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = closedPoint c b m ∧ run.corral m = corralSet c b m) ∧
      (∀ t < N,
        boxOracle c b (run.point t) = vertex (widths c b) (entering b t) ∧
        (run.corral (t + 1)).ncard = (t + 1).log2 + 2 ∧
        1 ≤ run.minorCount t ∧ run.minorCount t ≤ 2 ∧
        (run.corral (t + 1)).ncard = (run.corral t).ncard + if growthTime t then 1 else 0) ∧
      (∀ t < N,
        ((∃ p : ℕ, t = 2 ^ p - 1) ∧ run.minorCount t = 1 ∧
          run.corral (t + 1) = insert (vertex (widths c b) (entering b t)) (run.corral t)) ∨
        (¬(∃ p : ℕ, t = 2 ^ p - 1) ∧ run.minorCount t = 2 ∧
          ∃ ν : {j : Fin (b + 1) // j ∈ corralIndices b t},
            ν.val ∈ zeroBits b t ∧ (∀ r ∈ zeroBits b t, r ≤ ν.val) ∧
            run.corral (t + 1) = insert (vertex (widths c b) (entering b t))
              (run.corral t \ {vertex (widths c b) (corralSupport b t ν.val)}))) ∧
      run.point N = 0 ∧ run.corral N = Set.range (terminalVertices c b) ∧
      (∀ i, 0 < terminalWeights c b i) ∧ (∑ i, terminalWeights c b i = 1) ∧
      (∑ i, terminalWeights c b i • terminalVertices c b i = run.point N) ∧
      (∀ w, (∑ i, w i = 1) → (∑ i, w i • terminalVertices c b i = run.point N) →
        w = terminalWeights c b) ∧
      (∀ t < N,
        (boxOracle c b (run.point t) = vertex (widths c b) {0} ↔ t = 2 ^ b - 1) ∧
        (∀ j : Fin (b + 1), j ≠ 0 →
          (boxOracle c b (run.point t) = vertex (widths c b) {0, j} ↔
            t = 2 ^ b - 1 - 2 ^ (b - j.val)))) := by
  refine ⟨⟨explicitWolfeRun hc b⟩, ?_⟩
  intro N run
  obtain ⟨hN, hstate, hminor, hterminal⟩ := (wolfe_box_exact hc b).2 N run
  refine ⟨hN, hstate, ?_, ?_, hterminal, ?_, terminalWeights_pos hc b,
    terminalWeights_sum c b, ?_, ?_, ?_⟩
  · intro t ht
    have hm : t < 2 ^ b := by omega
    rw [(hstate t ht.le).1, (hstate t ht.le).2,
      (hstate (t + 1) (by omega)).2]
    exact ⟨closedPoint_oracle hc hm, corralSet_ncard hc (by omega) (by omega),
      (hminor t ht).1, (hminor t ht).2, corralSet_card_increment hc hm⟩
  · intro t ht
    have hstep := run.step t ht
    rw [(hstate t ht.le).1, (hstate t ht.le).2] at hstep
    have h := counter_major_schedule hc (by omega) hstep
    simpa only [growthTime_iff, (hstate t ht.le).2] using h
  · rw [(hstate N le_rfl).2, hN]
    exact (terminalCorral_range c b).symm
  · rw [hterminal]
    exact terminalWeights_combination hc b
  · intro w hs hp
    rw [hterminal] at hp
    exact terminalWeights_unique hc b w hs hp
  · intro t ht
    rw [(hstate t ht.le).1, closedPoint_oracle hc (by omega)]
    have hv (S T : Finset (Fin (b + 1))) :
        vertex (widths c b) S = vertex (widths c b) T ↔ S = T :=
      (vertex_injective (show 0 ≤ c by linarith) b).eq_iff
    simpa only [hv] using terminal_entry_times_unique (b := b) (t := t) (by omega)

end
end SPLP.Counter
