/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseAdvance
import SPLP.WindowScheduled
import SPLP.WindowCoinTape

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

theorem scheduled_before_terminal {c : ℝ} (hc : 10 ≤ c) {q n k : ℕ}
    (hk : q + n = k) (hq : 0 < q) (F : Rows (Fin n))
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c k ∅) N) (a : ℕ) (ha : a ≤ N)
    (hs : Represents c q n k hk F (run.corral a) (run.point a)) : a < N := by
  by_contra hn
  have he : a = N := by omega
  subst a
  have ht := run.terminal
  rw [hs.2] at ht
  have hzero := (fixed_window_stopping_iff hc q n k hk F (ho N)).mp ht
  omega

/-- A literal finite fresh-word execution advances the actual scheduled
Wolfe run by exactly its pivot count plus growth. Agreement is required
only on consumed words, so unused phase padding imposes no constraint
on the next phase's fresh calls. -/
theorem Execution.scheduled_advance {c : ℝ} (hc : 10 ≤ c) (r n k : ℕ)
    (hk : (r + 1) + n = k) (hk' : r + (n + 1) = k)
    (words : ℕ → ℕ → Bool)
    {F D : Rows (Fin n)} {tape : List (Fin n → Bool)} {ps : List (Fin n)}
    (hp : Execution F tape D ps)
    {o : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : ∀ t, IsVertexLinopt (boxVertices c k) (o t))
    (hw : ∀ t, RespectsWord c k (words t) (o t))
    {N : ℕ} (run : WolfeScheduledRun o (boxVertices c k ∅) N) (a : ℕ) (ha : a ≤ N)
    (hs : Represents c (r + 1) n k hk F (run.corral a) (run.point a))
    (hwords : ∀ t, t < ps.length + 1 → tape[t]? = some (fun i => words (a + t) (r + 1 + i.val))) :
    a + (ps.length + 1) ≤ N ∧
      Represents c r (n + 1) k hk' D.grow
        (run.corral (a + (ps.length + 1))) (run.point (a + (ps.length + 1))) := by
  induction hp generalizing a with
  | stop F word rest he =>
    have hword : word = fun i => words a (r + 1 + i.val) := by
      simpa using hwords 0 (by simp)
    have hlt := scheduled_before_terminal hc hk (by omega) F ho run a ha hs
    have he' : fixedSupport F (fun i => words a (r + 1 + i.val)) = ∅ := by rwa [← hword]
    have hh := word_major_grow hc r n k hk hk' (words a) F he' (hw a) hs (run.step a hlt)
    exact ⟨by simpa using Nat.succ_le_of_lt hlt, by simpa using hh.2⟩
  | @step F word rest he D ps tail ih =>
    have hword : word = fun i => words a (r + 1 + i.val) := by
      simpa using hwords 0 (by simp)
    have hlt := scheduled_before_terminal hc hk (by omega) F ho run a ha hs
    have hν : pivot F word he ∈ fixedSupport F (fun i => words a (r + 1 + i.val)) := by
      rw [← hword]
      exact pivot_mem F word he
    have hm : ∀ j ∈ fixedSupport F (fun i => words a (r + 1 + i.val)), j ≤ pivot F word he := by
      rw [← hword]
      exact pivot_max F word he
    have hh := word_major_replace hc hk (by omega) (words a) F (pivot F word he)
      hν hm (hw a) hs (run.step a hlt)
    have hr : F.replace (fixedSupport F (fun i => words a (r + 1 + i.val)))
        (pivot F word he) hν hm = advance F word he := by
      subst word
      rfl
    rw [hr] at hh
    have hrest : ∀ t, t < ps.length + 1 →
        rest[t]? = some (fun i => words (a + 1 + t) (r + 1 + i.val)) := by
      intro t ht
      have hh := hwords (t + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1] using hh
    have hnext := ih (a + 1) (by omega) hh.2 hrest
    have ht : a + 1 + (ps.length + 1) = a + (ps.length + 1 + 1) := by omega
    simpa only [List.length_cons, ht] using hnext

end
end SPLP.Window.Fresh
