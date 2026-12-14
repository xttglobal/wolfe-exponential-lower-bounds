/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowStateInvariant

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem fixed_oracle_inner (q n k : ℕ) (hk : q + n = k)
    (o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin q ⊕ Fin n)) :
    inner ℝ (o (fixedCoordinates q n k hk y)) (fixedCoordinates q n k hk y) =
      inner ℝ (pullbackOracle (fixedCoordinates q n k hk) o y) y := by
  have he : o (fixedCoordinates q n k hk y) =
      fixedCoordinates q n k hk (pullbackOracle (fixedCoordinates q n k hk) o y) :=
    ((fixedCoordinates q n k hk).apply_symm_apply _).symm
  rw [he, (fixedCoordinates q n k hk).inner_map_map]

theorem fixed_window_gap {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n k : ℕ) (hk : q + n = k) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o) :
    let y := fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)
    c + 1 < 2 * (‖y‖ ^ 2 - inner ℝ (o y) y) ∧ (1 / 4 : ℝ) < ‖y‖ ^ 2 := by
  dsimp only
  rw [fixed_oracle_inner, (fixedCoordinates q n k hk).norm_map]
  exact ⟨exponential_oracle_gap hc hq n F (fixed_oracle_linopt c q n k hk o ho),
    exponential_objective_gap hc hq n F⟩

/-- The actual stopping test holds exactly at zero prefix length, in the
original ambient coordinates and for every full-box vertex linopt. -/
theorem fixed_window_stopping_iff {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k)
    (F : Rows (Fin n)) {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) :
    let y := fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)
    (‖y‖ ^ 2 ≤ inner ℝ (o y) y) ↔ q = 0 := by
  constructor
  · intro hs
    by_contra hn
    have hg := (fixed_window_gap hc (Nat.pos_of_ne_zero hn) n k hk F ho).1
    nlinarith only [hs, hg, hc]
  · rintro rfl
    rw [exponential_terminal hc, map_zero]
    simp

theorem prefix_nonterminal_gaps {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfePrefix o (boxVertices c k ∅) N) (t : ℕ) (ht : t < N) :
    c + 1 < 2 * (‖run.point t‖ ^ 2 - inner ℝ (o (run.point t)) (run.point t)) ∧
      (1 / 4 : ℝ) < ‖run.point t‖ ^ 2 := by
  obtain ⟨q, n, hk, F, _, hy⟩ := (prefix_window_invariant hc k ho run).1 t ht.le
  have hq : 0 < q := by
    by_contra hn
    have hzero : q = 0 := by omega
    have hs := (fixed_window_stopping_iff hc q n k hk F ho).mpr hzero
    rw [← hy] at hs
    exact (not_le_of_gt (run.step t ht).1) hs
  rw [hy]
  exact fixed_window_gap hc hq n k hk F ho

/-- Every actual completed run terminates at the zero point; every earlier
completed corral is a literal nonterminal window with uniform positive gaps. -/
theorem run_window_invariant {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N) :
    (∀ t ≤ N, IsWindowState c k (run.corral t) (run.point t)) ∧
    (∀ t < N, run.minorCount t = 1 ∨ run.minorCount t = 2) ∧
    run.point N = 0 ∧
    (∀ t < N, c + 1 < 2 * (‖run.point t‖ ^ 2 - inner ℝ (o (run.point t)) (run.point t)) ∧
      (1 / 4 : ℝ) < ‖run.point t‖ ^ 2) ∧
    (∀ t ≤ N, run.point t = 0 ↔ t = N) := by
  have h := prefix_window_invariant hc k ho run.toPrefix
  have hg (t : ℕ) (ht : t < N) := prefix_nonterminal_gaps hc k ho run.toPrefix t ht
  dsimp only [WolfeRun.toPrefix] at h hg
  obtain ⟨q, n, hk, F, _, hy⟩ := h.1 N le_rfl
  have hstop := run.terminal
  rw [hy] at hstop
  have hq : q = 0 := (fixed_window_stopping_iff hc q n k hk F ho).mp hstop
  have hz : run.point N = 0 := by
    subst q
    rw [hy, exponential_terminal hc, map_zero]
  refine ⟨h.1, h.2, hz, hg, ?_⟩
  intro t ht
  constructor
  · intro he
    by_contra hn
    have hh := (hg t (lt_of_le_of_ne ht hn)).2
    change (1 / 4 : ℝ) < ‖run.point t‖ ^ 2 at hh
    rw [he] at hh
    norm_num at hh
  · rintro rfl
    exact hz

end
end SPLP.Window
