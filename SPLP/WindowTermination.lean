/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFiniteStates
import SPLP.RegularSimplexTermination

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- A nonterminal literal window admits a real next major cycle for every
full-box linopt. The local branch equivalences supply the correction. -/
theorem window_major_exists {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o)
    {C : Set (EuclideanSpace ℝ (Fin k))} {y : EuclideanSpace ℝ (Fin k)}
    (hstate : IsWindowState c k C y) (himp : inner ℝ (o y) y < ‖y‖ ^ 2) :
    ∃ C' y' m, WolfeMajorCycle o C y C' y' m := by
  obtain ⟨q, n, hk, F, rfl, rfl⟩ := hstate
  have hq : 0 < q := by
    by_contra hn
    have hs := (fixed_window_stopping_iff hc q n k hk F ho).mpr (show q = 0 by omega)
    exact (not_le_of_gt himp) hs
  let L := fixedCoordinates q n k hk
  let localOracle := pullbackOracle L o
  have hol := fixed_oracle_linopt c q n k hk o ho
  obtain ⟨W, _, _, _, _, hcases⟩ := exponential_major_classification hc hq n F hol
  have hex : ∃ D z m, WolfeMajorCycle localOracle
      (Set.range (vertices (prefixWidths c q) (windowWidths c q n) F))
      (point (prefixWidths c q) (windowWidths c q n) F) D z m := by
    rcases hcases with ⟨_, hgrow⟩ | ⟨ν, hν, hmax, hreplace⟩
    · exact ⟨_, _, 1, (hgrow _ _ 1).mpr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, 2, (hreplace _ _ 2).mpr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨D, z, m, hrun⟩ := hex
  let T := coordinateTransfer (fixedEquiv q n k hk)
  have hconj (x : EuclideanSpace ℝ (Fin q ⊕ Fin n)) :
      o (T.map x) = T.map (localOracle x) := (L.apply_symm_apply _).symm
  exact ⟨T.map '' D, T.map z, m, T.majorCycle_map hconj hrun⟩

/-- Finite-state strict descent and local continuation produce a completed
run for every full-box linopt. No trajectory or termination assumption is
used, and no finite set of trajectories is evaluated. -/
theorem termination {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) :
    ∃ N < Fintype.card (StateCode k), Nonempty (WolfeRun o (boxVertices c k ∅) N) := by
  have hzero : Nonempty (WolfePrefix o (boxVertices c k ∅) 0) :=
    ⟨⟨fun _ => boxVertices c k ∅, fun _ => {boxVertices c k ∅}, fun _ => 0,
      rfl, rfl, fun t ht => (Nat.not_lt_zero t ht).elim⟩⟩
  have hbad : ∃ N, ¬Nonempty (WolfePrefix o (boxVertices c k ∅) N) := by
    refine ⟨Fintype.card (StateCode k), ?_⟩
    rintro ⟨run⟩
    exact lt_irrefl _ (prefix_length_bound hc k ho run)
  let M := Nat.find hbad
  have hM : ¬Nonempty (WolfePrefix o (boxVertices c k ∅) M) := Nat.find_spec hbad
  have hMpos : 0 < M := by
    by_contra hn
    have he : M = 0 := by omega
    rw [he] at hM
    exact hM hzero
  have hprev : Nonempty (WolfePrefix o (boxVertices c k ∅) (M - 1)) := by
    by_contra hn
    exact Nat.find_min hbad (show M - 1 < M by omega) hn
  obtain ⟨run⟩ := hprev
  have hstop : ‖run.point (M - 1)‖ ^ 2 ≤ inner ℝ (o (run.point (M - 1))) (run.point (M - 1)) := by
    by_contra hn
    obtain ⟨C, y, m, hstep⟩ := window_major_exists hc k ho
      ((prefix_window_invariant hc k ho run).1 _ le_rfl) (lt_of_not_ge hn)
    have he : M - 1 + 1 = M := by omega
    have hex := run.append hstep
    rw [he] at hex
    exact hM ⟨hex⟩
  exact ⟨M - 1, prefix_length_bound hc k ho run, ⟨run.complete hstop⟩⟩

end
end SPLP.Window
