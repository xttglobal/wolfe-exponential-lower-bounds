/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowWordSuccessor

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Every literal fixed-word phase is followed by the actual completed
execution, ending at the grown terminal rows. The terminal stopping test
prevents the actual run from ending prematurely inside the phase. -/
theorem PolicyPhase.advance {c : ℝ} (hc : 10 ≤ c) (r n k : ℕ)
    (hk : (r + 1) + n = k) (hk' : r + (n + 1) = k) (τ : ℕ → Bool)
    {F D : Rows (Fin n)} {L : ℕ}
    (hp : PolicyPhase (fun G => fixedSupport G (fun i => τ (r + 1 + i.val))) F D L)
    {o : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (ho : IsVertexLinopt (boxVertices c k) o) (hw : RespectsWord c k τ o)
    {N : ℕ} (run : WolfeRun o (boxVertices c k ∅) N) (a : ℕ) (ha : a ≤ N)
    (hs : Represents c (r + 1) n k hk F (run.corral a) (run.point a)) :
    a + L ≤ N ∧ Represents c r (n + 1) k hk' D.grow (run.corral (a + L)) (run.point (a + L)) := by
  induction hp generalizing a with
  | done F he =>
    have hlt := represented_run_before_terminal hc hk (by omega) F ho run a ha hs
    have hh := word_major_grow hc r n k hk hk' τ F he hw hs (run.step a hlt)
    exact ⟨by omega, hh.2⟩
  | @step F ν hν hm D L tail ih =>
    have hlt := represented_run_before_terminal hc hk (by omega) F ho run a ha hs
    have hh := word_major_replace hc hk (by omega) τ F ν hν hm hw hs (run.step a hlt)
    have hi := ih (a + 1) (by omega) hh.2
    have he : a + 1 + L = a + (L + 1) := by omega
    simpa only [he] using hi

end
end SPLP.Window
