/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowOracleTransport

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- A literal completed window in the fixed original box coordinates. -/
def IsWindowState (c : ℝ) (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k))) (y : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ (q n : ℕ) (hk : q + n = k) (F : Rows (Fin n)),
    C = fixedCoordinates q n k hk '' Set.range (vertices (prefixWidths c q) (windowWidths c q n) F) ∧
    y = fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)

theorem initial_window_state (c : ℝ) (k : ℕ) :
    IsWindowState c k {boxVertices c k ∅} (boxVertices c k ∅) := by
  refine ⟨k, 0, Nat.add_zero k, Rows.empty, ?_, (initial_fixed_point c k).symm⟩
  rw [initial_vertices, Set.image_singleton]
  have he := initial_fixed_point c k
  rw [initial_point] at he
  rw [he]
  rfl

theorem fixed_growth_family (c : ℝ) (q n k : ℕ) (ho : (q + 1) + n = k)
    (hn : q + (n + 1) = k) (F : Rows (Fin n)) :
    fixedCoordinates (q + 1) n k ho ''
      Set.range (enlargedFamily (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅) =
    fixedCoordinates q (n + 1) k hn ''
      Set.range (vertices (prefixWidths c q) (windowWidths c q (n + 1)) F.grow) := by
  rw [← growth_family c q n F, ← Set.image_comp]
  have he : fixedCoordinates q (n + 1) k hn ∘ growthMap q n = fixedCoordinates (q + 1) n k ho :=
    funext (growth_fixed_coordinates q n k ho hn)
  rw [he]

/-- Closure for an arbitrary executed major cycle; the oracle and the
actual run supply all insertion and correction data. -/
theorem window_state_step {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)} {m : ℕ}
    (hstate : IsWindowState c k C y) (run : WolfeMajorCycle o C y C' y' m) :
    IsWindowState c k C' y' ∧ (m = 1 ∨ m = 2) := by
  obtain ⟨q, n, hk, F, rfl, rfl⟩ := hstate
  obtain ⟨D, z, hrun, hD, hz⟩ := fixed_major_pullback q n k hk o _ _ run
  have hq : 0 < q := by
    by_contra hn
    have he : q = 0 := by omega
    subst q
    have hh := hrun.1
    rw [exponential_terminal hc] at hh
    simpa using hh
  have hol := fixed_oracle_linopt c q n k hk o ho
  obtain ⟨W, henter, hW, hin, hneg, hcases⟩ := exponential_major_classification hc hq n F hol
  rcases hcases with ⟨hzero, hgrow⟩ | ⟨ν, hν, hmax, hreplace⟩
  · obtain ⟨hm, hset, hpoint⟩ := (hgrow D z m).mp hrun
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    have hk' : r + (n + 1) = k := by omega
    refine ⟨⟨r, n + 1, hk', F.grow, ?_, ?_⟩, Or.inl hm⟩
    · rw [hD, hset]
      exact fixed_growth_family c r n k hk hk' F
    · rw [hz, hpoint]
      exact exponential_growth_fixed_point hc r n k hk hk' F
  · obtain ⟨hm, hset, hpoint⟩ := (hreplace D z m).mp hrun
    exact ⟨⟨q, n, hk, F.replace W ν hν hmax, by rw [hD, hset], by rw [hz, hpoint]⟩, Or.inr hm⟩

/-- Every completed corral in every legal finite execution prefix has the
literal window form, including the prescribed initial singleton. -/
theorem prefix_window_invariant {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    {N : ℕ} (run : WolfePrefix o (boxVertices c k ∅) N) :
    (∀ t ≤ N, IsWindowState c k (run.corral t) (run.point t)) ∧
    (∀ t < N, run.minorCount t = 1 ∨ run.minorCount t = 2) := by
  have hs : ∀ t ≤ N, IsWindowState c k (run.corral t) (run.point t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [run.initial, run.initial_corral]
      exact initial_window_state c k
    | succ t ih =>
      intro ht
      exact (window_state_step hc k ho (ih (by omega)) (run.step t (by omega))).1
  exact ⟨hs, fun t ht => (window_state_step hc k ho (hs t ht.le) (run.step t ht)).2⟩

end
end SPLP.Window
