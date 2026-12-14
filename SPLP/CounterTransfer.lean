/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterBox
import SPLP.WolfeAffineTransfer

/-! The counter lower bound survives the affine block reduction for arbitrary
legal executions, not just the image of a selected reference execution. -/

namespace SPLP.Counter
noncomputable section

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every prefix of every image-space Wolfe run is forced by the box proof. -/
theorem transferredRun_prefix {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (T : AffineNormTransfer (EuclideanSpace ℝ (Fin (b + 1))) F)
    {oracle : F → F} (horacle : ∀ x, oracle (T.map x) = T.map (boxOracle c b x))
    (run : WolfeRun oracle (T.map (vertex (widths c b) ∅)) N) :
    ∀ m, m ≤ N → m ≤ 2 ^ b →
      run.point m = T.map (closedPoint c b m) ∧ run.corral m = T.map '' corralSet c b m := by
  intro m
  induction m with
  | zero =>
    intro _ _
    constructor
    · rw [run.initial, closedPoint_initial]
    · rw [run.initial_corral, corralSet_initial, Set.image_singleton]
  | succ m ih =>
    intro hmN hmM
    obtain ⟨hy, hC⟩ := ih (by omega) (by omega)
    have hstep := run.step m (by omega)
    rw [hy, hC] at hstep
    obtain ⟨D, z, hsource, hD, hz⟩ := T.majorCycle_pullback horacle hstep
    obtain ⟨hD', hz', _, _⟩ := counter_major_forced hc (by omega) hsource
    exact ⟨hz.trans (congrArg T.map hz'), hD.trans (congrArg (fun C => T.map '' C) hD')⟩

theorem transferredRun_length {c : ℝ} (hc : 3 ≤ c) {b N : ℕ}
    (T : AffineNormTransfer (EuclideanSpace ℝ (Fin (b + 1))) F)
    {oracle : F → F} (horacle : ∀ x, oracle (T.map x) = T.map (boxOracle c b x))
    (run : WolfeRun oracle (T.map (vertex (widths c b) ∅)) N) : N = 2 ^ b := by
  have hp := transferredRun_prefix hc T horacle run
  by_cases hlt : N < 2 ^ b
  · have hstop := run.terminal
    rw [(hp N le_rfl hlt.le).1, horacle] at hstop
    have hi := (T.improving_iff _ _).mpr (closedPoint_improving hc hlt)
    exact (hi.not_ge hstop).elim
  · have hMN : 2 ^ b ≤ N := by omega
    by_contra hne
    have hi := (run.step (2 ^ b) (by omega)).1
    rw [(hp (2 ^ b) hMN le_rfl).1, closedPoint_terminal, horacle] at hi
    have hbad := (T.improving_iff _ _).mp hi
    simp at hbad

/-- Nonvacuous exponential lower bound and exact trajectory in the image
space, with no assumed correspondence for an arbitrary completed run. -/
theorem transferred_wolfe_exact {c : ℝ} (hc : 3 ≤ c) (b : ℕ)
    (T : AffineNormTransfer (EuclideanSpace ℝ (Fin (b + 1))) F)
    {oracle : F → F} (horacle : ∀ x, oracle (T.map x) = T.map (boxOracle c b x)) :
    Nonempty (WolfeRun oracle (T.map (vertex (widths c b) ∅)) (2 ^ b)) ∧
    ∀ N (run : WolfeRun oracle (T.map (vertex (widths c b) ∅)) N),
      N = 2 ^ b ∧
      (∀ m ≤ N, run.point m = T.map (closedPoint c b m) ∧ run.corral m = T.map '' corralSet c b m) ∧
      (∀ m < N, 1 ≤ run.minorCount m ∧ run.minorCount m ≤ 2) ∧
      run.point N = T.map 0 := by
  refine ⟨⟨T.mapRun horacle (explicitWolfeRun hc b)⟩, ?_⟩
  intro N run
  have hN := transferredRun_length hc T horacle run
  have hp : ∀ m ≤ N, run.point m = T.map (closedPoint c b m) ∧
      run.corral m = T.map '' corralSet c b m := by
    intro m hm
    exact transferredRun_prefix hc T horacle run m hm (by omega)
  refine ⟨hN, hp, ?_, ?_⟩
  · intro m hm
    have hstep := run.step m hm
    rw [(hp m hm.le).1, (hp m hm.le).2] at hstep
    obtain ⟨D, z, hsource, _, _⟩ := T.majorCycle_pullback horacle hstep
    exact (counter_major_forced hc (by omega) hsource).2.2
  · rw [(hp N le_rfl).1, hN, closedPoint_terminal]

end
end SPLP.Counter
