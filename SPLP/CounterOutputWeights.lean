/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterRun

namespace SPLP.Counter
noncomputable section

theorem counter_output_weights {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b)
    {B : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n)
    {κ : Type} [Fintype κ] (q : κ → EuclideanSpace ℝ (Fin (b + 1))) (z : κ → ℝ)
    (hq : AffineIndependent ℝ q) (hr : Set.range q = corralSet c b (m + 1))
    (hs : ∑ j, z j = 1) (hp : (∑ j, z j • q j) = closedPoint c b (m + 1)) :
    ∃ e : B ≃ κ, (∀ i : B, q (e i) = enlargedVertices c b m i.val) ∧
      ∀ i : B, u i.val = z (e i) := by
  have hout := (counter_minor_cycle hc hm).2 B u n run
  have hsum := run.output_projection.1.1
  have hsumB : (∑ i : B, u i.val) = 1 := by
    have h := Finset.sum_attach B u
    simp only [Finset.attach_eq_univ] at h
    exact h.trans hsum
  have hpB : AffineIndependent ℝ (fun i : B => enlargedVertices c b m i.val) :=
    AffineIndependent.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩ (enlarged_affineIndependent hc hm)
  have hrB : Set.range (fun i : B => enlargedVertices c b m i.val) = Set.range q := by
    rw [hr, ← hout.2.2.1]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hptB : (∑ i : B, u i.val • enlargedVertices c b m i.val) = ∑ j, z j • q j := by
    have h := Finset.sum_attach B (fun i => u i • enlargedVertices c b m i)
    simp only [Finset.attach_eq_univ] at h
    exact h.trans (hout.2.2.2.trans hp.symm)
  exact barycentric_reindex_unique hpB hq hrB hsumB hs hptB

/-- The actual output coefficients, attached to the same physical vertices,
are precisely the next nonterminal corral's printed coefficients. -/
theorem counter_next_coefficients {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m + 1 < 2 ^ b)
    {B : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n) :
    ∃ e : B ≃ Option {j : Fin (b + 1) // j ∈ corralIndices b (m + 1)},
      (∀ i : B, activeCorralVertices c b (m + 1) (e i) = enlargedVertices c b m i.val) ∧
      ∀ i : B, u i.val = activeWeights c b (m + 1) (e i) := by
  exact counter_output_weights hc (by omega) run (activeCorralVertices c b (m + 1))
    (activeWeights c b (m + 1)) (activeCorral_affineIndependent (by linarith) b (m + 1))
    (activeCorral_range c hm) (activeWeights_sum c hm) (activeWeights_combination hc hm)

/-- The actual terminal output coefficients are exactly the printed terminal
weights, with their physical vertices preserved by the relabeling. -/
theorem counter_terminal_coefficients {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m + 1 = 2 ^ b)
    {B : Finset (CycleIndex b m)} {u : CycleIndex b m → ℝ} {n : ℕ}
    (run : MinorCorrection (enlargedVertices c b m) Finset.univ (warmWeights c b m) B u n) :
    ∃ e : B ≃ Option (Fin (b + 1)),
      (∀ i : B, terminalVertices c b (e i) = enlargedVertices c b m i.val) ∧
      ∀ i : B, u i.val = terminalWeights c b (e i) := by
  apply counter_output_weights hc (by omega) run (terminalVertices c b) (terminalWeights c b)
    (terminal_affineIndependent hc b)
  · rw [hm]
    exact terminalCorral_range c b
  · exact terminalWeights_sum c b
  · rw [hm, closedPoint_terminal]
    exact terminalWeights_combination hc b

end
end SPLP.Counter
