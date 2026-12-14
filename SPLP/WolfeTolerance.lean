/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeOracleSchedule

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linearOracleGap (K : Set E) (y : E) : ℝ :=
  ‖y‖ ^ 2 - sInf ((fun z => inner ℝ z y) '' K)

theorem linearOracleGap_eq {K : Set E} {y v : E} (hv : v ∈ K)
    (hmin : ∀ z ∈ K, inner ℝ v y ≤ inner ℝ z y) :
    linearOracleGap K y = ‖y‖ ^ 2 - inner ℝ v y := by
  have h : IsLeast ((fun z => inner ℝ z y) '' K) (inner ℝ v y) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmin z hz
  rw [linearOracleGap, h.csInf_eq]

/-- The actual tolerance stopping rule on a fixed execution prefix. Every
previous oracle call must have continued, and the last one must stop. -/
def WolfeScheduledPrefix.StopsWithTolerance {o : ℕ → E → E} {x : E} {N : ℕ}
    (run : WolfeScheduledPrefix o x N) (η : ℝ) : Prop :=
  (∀ t < N, η < ‖run.point t‖ ^ 2 - inner ℝ (o t (run.point t)) (run.point t)) ∧
  ‖run.point N‖ ^ 2 - inner ℝ (o N (run.point N)) (run.point N) ≤ η

end
end SPLP
