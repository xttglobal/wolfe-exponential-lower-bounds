/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A two-sided feasible perturbation through the midpoint of a segment
face is parallel to that segment. The face is Mathlib's `IsExtreme`, not
an assumed direction certificate. -/
namespace SPLP
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem extreme_segment_midpoint_line {P : Set E} {x y d : E}
    (hface : IsExtreme ℝ P (segment ℝ x y))
    (hplus : (1 / 2 : ℝ) • (x + y) + d ∈ P)
    (hminus : (1 / 2 : ℝ) • (x + y) - d ∈ P) :
    ∃ t : ℝ, d = t • (x - y) := by
  have hc : (1 / 2 : ℝ) • (x + y) ∈ segment ℝ x y :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hmid : (1 / 2 : ℝ) • (x + y) ∈ openSegment ℝ
      ((1 / 2 : ℝ) • (x + y) + d) ((1 / 2 : ℝ) • (x + y) - d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hu := hface.left_mem_of_mem_openSegment hplus hminus hc
    hmid
  obtain ⟨a, b, _, _, hab, hu⟩ := hu
  have hb : b = 1 - a := by linarith
  subst b
  refine ⟨a - 1 / 2, ?_⟩
  calc
    d = (a • x + (1 - a) • y) - (1 / 2 : ℝ) • (x + y) := by rw [hu]; abel
    _ = (a - 1 / 2) • (x - y) := by module

end
end SPLP
