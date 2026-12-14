/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfePrefixSplice

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WolfePrefix.truncate {o : E → E} {x : E} {N : ℕ}
    (run : WolfePrefix o x N) (m : ℕ) (hm : m≤N) : WolfePrefix o x m where
  point := run.point
  corral := run.corral
  minorCount := run.minorCount
  initial := run.initial
  initial_corral := run.initial_corral
  step := fun i hi => run.step i (lt_of_lt_of_le hi hm)

def WolfePrefix.complete {o : E → E} {x : E} {N : ℕ}
    (run : WolfePrefix o x N)
    (hstop : ‖run.point N‖^2≤ inner ℝ (o (run.point N)) (run.point N)) : WolfeRun o x N where
  point := run.point
  corral := run.corral
  minorCount := run.minorCount
  initial := run.initial
  initial_corral := run.initial_corral
  step := run.step
  terminal := hstop

/-- Splicing preserves actual termination and all executed suffix states.
The suffix may use any legal minor-deletion policy. -/
theorem WolfePrefix.splice_complete {o : E → E} {x z : E} {M N a : ℕ}
    (left : WolfePrefix o x M) (right : WolfeRun o z N) (hM : 0<M) (ha : a≤N)
    (hpoint : left.point M=right.point a) (hcorral : left.corral M=right.corral a) :
    ∃ joined : WolfeRun o x (M+(N-a)),
      (∀ m,a≤m → m≤N → joined.point (M+(m-a))=right.point m ∧
        joined.corral (M+(m-a))=right.corral m) ∧
      (∀ m,a≤m → m<N → joined.minorCount (M+(m-a))=right.minorCount m) := by
  obtain ⟨joinedPrefix,hs,hminor⟩ := left.splice_after right.toPrefix hM ha hpoint hcorral
  have hstop : ‖joinedPrefix.point (M+(N-a))‖^2 ≤
      inner ℝ (o (joinedPrefix.point (M+(N-a)))) (joinedPrefix.point (M+(N-a))) := by
    rw [(hs N ha le_rfl).1]
    exact right.terminal
  exact ⟨joinedPrefix.complete hstop,hs,hminor⟩

end
end SPLP
