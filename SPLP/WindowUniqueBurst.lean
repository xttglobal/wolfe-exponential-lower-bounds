/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUniqueBlockRows
import SPLP.UniqueCallCounting

namespace SPLP
noncomputable section
open scoped Classical

def TiedVertexMinimum {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : κ → E) (y : E) : Prop :=
  ∃ i j, p i ≠ p j ∧ (∀ a, inner ℝ (p i) y ≤ inner ℝ (p a) y) ∧
    (∀ a, inner ℝ (p j) y ≤ inner ℝ (p a) y)

theorem not_unique_iff_two_minimizers {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : κ → E} {o : E → E} (ho : IsVertexLinopt p o) (y : E) :
    ¬ UniqueVertexOracleAt p o y ↔ TiedVertexMinimum p y := by
  constructor
  · intro h
    simp only [UniqueVertexOracleAt, not_forall, _root_.not_imp] at h
    obtain ⟨i, hmin, hne⟩ := h
    obtain ⟨j, hj⟩ := (ho y).1
    refine ⟨i, j, by rwa [hj], hmin, ?_⟩
    rw [hj]
    exact (ho y).2
  · rintro ⟨i, j, hne, hi, hj⟩ hu
    exact hne ((hu i hi).trans (hu j hj).symm)

namespace Window

/-- The first printed clause, on actual calls and their actual corrals.
Within one window the size and coordinate split remain fixed. -/
theorem within_window_unique_bound {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) (a L q n : ℕ) (hk : q + n = k)
    (hbound : a + L ≤ N)
    (hu : ∀ t < L, UniqueVertexOracleAt (boxVertices c k) (o (a + t)) (run.point (a + t)))
    (hwindow : ∀ t < L, ∃ F : Rows (Fin n),
      Represents c q n k hk F (run.corral (a + t)) (run.point (a + t))) :
    L ≤ max 1 (n - 1) := by
  by_cases hL : L = 0
  · subst L
    omega
  obtain ⟨F, hs⟩ := hwindow 0 (by omega)
  simp only [Nat.add_zero] at hs
  by_cases hn : n = 0
  · subst n
    have hb : L ≤ 1 := by
      by_contra hbig
      obtain ⟨G, hg⟩ := hwindow 1 (by omega)
      have he : point (prefixWidths c q) (windowWidths c q 0) G =
          point (prefixWidths c q) (windowWidths c q 0) F := by simp [point, Residual.point]
      have hy : run.point (a + 1) = run.point a :=
        hg.2.trans ((congrArg (fixedCoordinates q 0 k hk) he).trans hs.2.symm)
      have hd := window_major_norm_lt hc k (ho a) ⟨q, 0, hk, F, hs.1, hs.2⟩ (run.step a (by omega))
      rw [hy] at hd
      exact lt_irrefl _ hd
    simpa using hb
  · exact nonempty_unique_block_bound hc q n k hk (Nat.pos_of_ne_zero hn) ho run a L hbound hu F hs

/-- Every unique block of the actual execution has the printed uniform
bound. Growth can only occur at its end, except for the initial empty case. -/
theorem actual_unique_blocks_bounded {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) :
    UniqueBlocksBounded (fun t => UniqueVertexOracleAt (boxVertices c k) (o t) (run.point t))
      N (max 2 (k - 2)) := by
  intro a L hbound hu
  by_cases hL : L = 0
  · subst L
    omega
  obtain ⟨q, n, hk, F, hC, hy⟩ := (scheduled_prefix_invariant hc k ho run).1 a (by omega)
  have hs : Represents c q n k hk F (run.corral a) (run.point a) := ⟨hC, hy⟩
  have hq := represented_improving_prefix_pos hc q n k hk F hs (ho a) (run.step a (by omega)).1
  by_cases hn : n = 0
  · subst n
    exact (empty_unique_block_bound hc q k hk ho run a L hbound hu F hs).trans (le_max_left _ _)
  · have hb := nonempty_unique_block_bound hc q n k hk (Nat.pos_of_ne_zero hn) ho run a L hbound hu F hs
    omega

def uniqueCallCount (c : ℝ) (k : ℕ)
    (o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (y : ℕ → EuclideanSpace ℝ (Fin k)) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun t => UniqueVertexOracleAt (boxVertices c k) (o t) (y t))).card

def tiedCallCount (c : ℝ) (k : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin k)) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun t => TiedVertexMinimum (boxVertices c k) (y t))).card

theorem actual_unique_tied_counts {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) :
    let U := uniqueCallCount c k o run.point N
    let R := tiedCallCount c k run.point N
    let b := max 2 (k - 2)
    U + R = N ∧ U ≤ b * (R + 1) ∧ ((N : ℝ) - b) / (b + 1) ≤ R := by
  have hh := unique_tied_counts
    (fun t => UniqueVertexOracleAt (boxVertices c k) (o t) (run.point t)) N (max 2 (k - 2))
    (actual_unique_blocks_bounded hc k ho run)
  have he : (Finset.range N).filter (fun t => ¬ UniqueVertexOracleAt (boxVertices c k) (o t) (run.point t)) =
      (Finset.range N).filter (fun t => TiedVertexMinimum (boxVertices c k) (run.point t)) := by
    apply Finset.filter_congr
    intro t _
    exact not_unique_iff_two_minimizers (ho t) (run.point t)
  dsimp only at hh
  rw [he] at hh
  exact hh

/-- Proposition `prop:uniqueburst`: the fixed-window bound and
whole-run inequalities, for all actual prefixes and all adaptive tie choices. -/
theorem unique_burst {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) :
    (∀ a L q n (hk : q + n = k), a + L ≤ N →
      (∀ t < L, UniqueVertexOracleAt (boxVertices c k) (o (a + t)) (run.point (a + t))) →
      (∀ t < L, ∃ F : Rows (Fin n), Represents c q n k hk F (run.corral (a + t)) (run.point (a + t))) →
      L ≤ max 1 (n - 1)) ∧
    (let U := uniqueCallCount c k o run.point N
     let R := tiedCallCount c k run.point N
     let b := max 2 (k - 2)
     U + R = N ∧ U ≤ b * (R + 1) ∧ ((N : ℝ) - b) / (b + 1) ≤ R) :=
  ⟨within_window_unique_bound hc k ho run, actual_unique_tied_counts hc k ho run⟩

/-- An explicit quantitative form of the final exponential-many-ties
consequence, for any exponential lower bound on the executed duration. -/
theorem exponential_tied_calls {c : ℝ} (hc : 10 ≤ c) (k : ℕ)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) (m : ℕ) (hN : 2 ^ m ≤ N) :
    (((2 : ℝ) ^ m) - (max 2 (k - 2) : ℕ)) / ((max 2 (k - 2) : ℕ) + 1) ≤
      tiedCallCount c k run.point N := by
  have hh := (actual_unique_tied_counts hc k ho run).2.2
  have hcast : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < (max 2 (k - 2) : ℕ) + 1 := by positivity
  exact (div_le_div_of_nonneg_right (sub_le_sub_right hcast _) hden.le).trans hh

end Window
end
end SPLP
