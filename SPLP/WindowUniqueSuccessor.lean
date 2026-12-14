/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUniqueOracle
import SPLP.WindowScheduled

namespace SPLP.Window
noncomputable section
open scoped Classical

def Represents (c : ℝ) (q n k : ℕ) (hk : q + n = k) (F : Rows (Fin n))
    (C : Set (EuclideanSpace ℝ (Fin k))) (y : EuclideanSpace ℝ (Fin k)) : Prop :=
  C = fixedCoordinates q n k hk '' Set.range (vertices (prefixWidths c q) (windowWidths c q n) F) ∧
  y = fixedCoordinates q n k hk (point (prefixWidths c q) (windowWidths c q n) F)

theorem represented_improving_prefix_pos {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k)
    (F : Rows (Fin n)) {C : Set (EuclideanSpace ℝ (Fin k))} {y : EuclideanSpace ℝ (Fin k)}
    (hs : Represents c q n k hk F C y)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    (himp : inner ℝ (o y) y < ‖y‖ ^ 2) : 0 < q := by
  by_contra hn
  have hh := (fixed_window_stopping_iff hc q n k hk F ho).mpr (show q = 0 by omega)
  rw [← hs.2] at hh
  exact (not_le_of_gt himp) hh

/-- The exact successor of an actual unique call, with the actual original
coordinates retained. The replacement support is forced to be negative. -/
theorem unique_major_successor {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k)
    (F : Rows (Fin n)) {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)}
    (hs : Represents c q n k hk F C y)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (ho : IsVertexLinopt (boxVertices c k) o)
    (hu : UniqueVertexOracleAt (boxVertices c k) o y) {m : ℕ} (run : WolfeMajorCycle o C y C' y' m) :
    (∃ (r : ℕ) (hr : q = r + 1) (hk' : r + (n + 1) = k),
      Represents c r (n + 1) k hk' F.grow C' y') ∨
    ∃ (ν : Fin n) (G : Rows (Fin n)), NegativeUpdate F G ν ∧ Represents c q n k hk G C' y' := by
  have hq := represented_improving_prefix_pos hc q n k hk F hs ho run.1
  have hFu : UniqueRows F := (fixed_unique_oracle_iff hc hq n k hk F ho).mp (by rwa [← hs.2])
  have hrun := run
  rw [hs.1, hs.2] at hrun
  obtain ⟨D, z, hlocal, hD, hz⟩ := fixed_major_pullback q n k hk o _ _ hrun
  obtain ⟨W, _, _, hin, hneg, hcases⟩ :=
    exponential_major_classification hc hq n F (fixed_oracle_linopt c q n k hk o ho)
  have hW : W = negativeSupport F := by
    ext i
    simp only [negativeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => lt_of_le_of_ne (hin i hi) (hFu i), hneg i⟩
  subst W
  rcases hcases with ⟨_, hgrow⟩ | ⟨ν, hν, hmax, hreplace⟩
  · obtain ⟨_, hset, hpoint⟩ := (hgrow D z m).mp hlocal
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    have hk' : r + (n + 1) = k := by omega
    refine Or.inl ⟨r, rfl, hk', ?_, ?_⟩
    · rw [hD, hset]
      exact fixed_growth_family c r n k hk hk' F
    · rw [hz, hpoint]
      exact exponential_growth_fixed_point hc r n k hk hk' F
  · obtain ⟨_, hset, hpoint⟩ := (hreplace D z m).mp hlocal
    exact Or.inr ⟨ν, _, ⟨hν, hmax, rfl⟩, by rw [hD, hset], by rw [hz, hpoint]⟩

/-- Growth from a nonempty window cannot lie between two unique improving
calls. This avoids reconstructing a canonical representation of every corral. -/
theorem unique_nonempty_successor {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k)
    (hn : 0 < n) (F : Rows (Fin n))
    {C C' : Set (EuclideanSpace ℝ (Fin k))} {y y' : EuclideanSpace ℝ (Fin k)}
    (hs : Represents c q n k hk F C y)
    {o o' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) (ho' : IsVertexLinopt (boxVertices c k) o')
    (hu : UniqueVertexOracleAt (boxVertices c k) o y)
    (hu' : UniqueVertexOracleAt (boxVertices c k) o' y')
    (himp' : inner ℝ (o' y') y' < ‖y'‖ ^ 2) {m : ℕ} (run : WolfeMajorCycle o C y C' y' m) :
    ∃ (ν : Fin n) (G : Rows (Fin n)), NegativeUpdate F G ν ∧ Represents c q n k hk G C' y' := by
  rcases unique_major_successor hc q n k hk F hs ho hu run with ⟨r, _, hk', hg⟩ | hrep
  · have hr := represented_improving_prefix_pos hc r (n + 1) k hk' F.grow hg ho' himp'
    have hgu : UniqueRows F.grow := (fixed_unique_oracle_iff hc hr (n + 1) k hk' F.grow ho').mp
      (by rwa [← hg.2])
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact (grow_not_unique F hgu).elim
  · exact hrep

end
end SPLP.Window
