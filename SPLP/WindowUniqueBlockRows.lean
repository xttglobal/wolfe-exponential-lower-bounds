/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowUniqueSuccessor
import SPLP.WindowBurstBound

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Lift a block of actual unique improving calls from a nonempty window
into literal row replacements, retaining its original-coordinate states. -/
theorem unique_block_rows {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k) (hn : 0 < n)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) (a L : ℕ)
    (hbound : a + L ≤ N)
    (hu : ∀ t < L, UniqueVertexOracleAt (boxVertices c k) (o (a + t)) (run.point (a + t)))
    (F : Rows (Fin n)) (hs : Represents c q n k hk F (run.corral a) (run.point a)) :
    ∃ rows : ℕ → Rows (Fin n), rows 0 = F ∧
      (∀ t < L, Represents c q n k hk (rows t) (run.corral (a + t)) (run.point (a + t)) ∧ UniqueRows (rows t)) ∧
      (∀ t, t + 1 < L → ∃ ν, NegativeUpdate (rows t) (rows (t + 1)) ν) := by
  induction L generalizing a F with
  | zero =>
    exact ⟨fun _ => F, rfl, fun t ht => by omega, fun t ht => by omega⟩
  | succ L ih =>
    have hcall := run.step a (by omega)
    have hq := represented_improving_prefix_pos hc q n k hk F hs (ho a) hcall.1
    have hFu : UniqueRows F := (fixed_unique_oracle_iff hc hq n k hk F (ho a)).mp (by
      rw [← hs.2]
      simpa using hu 0 (by omega))
    cases L with
    | zero =>
      refine ⟨fun _ => F, rfl, ?_, fun t ht => by omega⟩
      intro t ht
      have he : t = 0 := by omega
      subst t
      simpa using And.intro hs hFu
    | succ L =>
      obtain ⟨ν, G, hFG, hsG⟩ := unique_nonempty_successor hc q n k hk hn F hs (ho a) (ho (a + 1))
        (by simpa using hu 0 (by omega)) (by simpa using hu 1 (by omega))
        (run.step (a + 1) (by omega)).1 hcall
      have hutail : ∀ t < L + 1, UniqueVertexOracleAt (boxVertices c k) (o (a + 1 + t)) (run.point (a + 1 + t)) := by
        intro t ht
        have he : a + 1 + t = a + (t + 1) := by omega
        rw [he]
        exact hu (t + 1) (by omega)
      obtain ⟨rows, hr0, hrstates, hrsteps⟩ := ih (a := a + 1) (F := G) (by omega) hutail hsG
      let joined : ℕ → Rows (Fin n) := fun t => Nat.casesOn t F rows
      refine ⟨joined, rfl, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa [joined] using And.intro hs hFu
        | succ t =>
          have he : a + (t + 1) = a + 1 + t := by omega
          simpa only [joined, Nat.casesOn, he] using hrstates t (by omega)
      · intro t ht
        cases t with
        | zero =>
          refine ⟨ν, ?_⟩
          change NegativeUpdate F (rows 0) ν
          rw [hr0]
          exact hFG
        | succ t => simpa only [joined, Nat.casesOn] using hrsteps t (by omega)

theorem nonempty_unique_block_bound {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ) (hk : q + n = k) (hn : 0 < n)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) (a L : ℕ) (hbound : a + L ≤ N)
    (hu : ∀ t < L, UniqueVertexOracleAt (boxVertices c k) (o (a + t)) (run.point (a + t)))
    (F : Rows (Fin n)) (hs : Represents c q n k hk F (run.corral a) (run.point a)) :
    L ≤ max 1 (n - 1) := by
  obtain ⟨rows, _, hstates, hsteps⟩ := unique_block_rows hc q n k hk hn ho run a L hbound hu F hs
  exact row_burst_bound rows (fun t ht => (hstates t ht).2) hsteps

theorem empty_unique_block_bound {c : ℝ} (hc : 10 ≤ c) (q k : ℕ) (hk : q + 0 = k)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t)) {N : ℕ}
    (run : WolfeScheduledPrefix o (boxVertices c k ∅) N) (a L : ℕ) (hbound : a + L ≤ N)
    (hu : ∀ t < L, UniqueVertexOracleAt (boxVertices c k) (o (a + t)) (run.point (a + t)))
    (F : Rows (Fin 0)) (hs : Represents c q 0 k hk F (run.corral a) (run.point a)) : L ≤ 2 := by
  by_contra hn
  have hcall := run.step a (by omega)
  rcases unique_major_successor hc q 0 k hk F hs (ho a) (by simpa using hu 0 (by omega)) hcall with
    ⟨r, _, hk', hg⟩ | ⟨ν, _, _, _⟩
  · have hutail : ∀ t < L - 1, UniqueVertexOracleAt (boxVertices c k) (o (a + 1 + t)) (run.point (a + 1 + t)) := by
      intro t ht
      have he : a + 1 + t = a + (t + 1) := by omega
      rw [he]
      exact hu (t + 1) (by omega)
    have hb := nonempty_unique_block_bound hc r 1 k hk' (by omega) ho run
      (a + 1) (L - 1) (by omega) hutail F.grow hg
    omega
  · exact Fin.elim0 ν

end
end SPLP.Window
