/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRatioStep

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π κ : Type} [Fintype π] [Fintype κ] [LinearOrder κ]

def Rows.replace (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) : Rows κ where
  row j := if j = ν then W else F.row j
  diagonal j := by
    by_cases hj : j = ν
    · simpa [hj] using hν
    · simpa [hj] using F.diagonal j
  lower j r hr := by
    by_cases hj : j = ν
    · subst j
      exact hmax r (by simpa using hr)
    · exact F.lower j r (by simpa [hj] using hr)

def replacementIndex (ν : κ) : Option κ → Option (Option κ)
  | none => none
  | some j => if j = ν then some none else some (some j)

theorem replacement_column (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (j : κ) :
    column d e (F.replace W ν hν hmax) j = if j = ν then enteringColumn d e W else column d e F j := by
  by_cases hj : j = ν
  · subst j
    ext r
    cases r <;> simp [column, enteringColumn, Rows.replace]
  · ext r
    cases r <;> simp [column, enteringColumn, Rows.replace, hj]

theorem replacement_vertex (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (i : Option κ) :
    vertices d e (F.replace W ν hν hmax) i = enlargedFamily d e F W (replacementIndex ν i) := by
  cases i with
  | none => rfl
  | some j =>
    change anchor - column d e (F.replace W ν hν hmax) j = _
    rw [replacement_column]
    by_cases hj : j = ν <;> simp [hj, replacementIndex, enlargedFamily, Residual.vertices, enlargedColumns]

theorem replacement_survivor_set (d : π → ℝ) (e : κ → ℝ) (F : Rows κ) (W : Finset κ) (ν : κ)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    maintainedSet (enlargedFamily d e F W) (Finset.univ \ {some (some ν)}) =
      Set.range (vertices d e (F.replace W ν hν hmax)) := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hne : i ≠ some (some ν) := by simpa using hi
    rcases i with _ | (_ | j)
    · exact ⟨none, rfl⟩
    · refine ⟨some ν, ?_⟩
      rw [replacement_vertex]
      simp [replacementIndex]
    · have hj : j ≠ ν := by simpa using hne
      refine ⟨some j, ?_⟩
      rw [replacement_vertex]
      simp [replacementIndex, hj]
  · rintro ⟨i, rfl⟩
    refine ⟨replacementIndex ν i, ?_, (replacement_vertex d e F W ν hν hmax i).symm⟩
    cases i with
    | none => simp [replacementIndex]
    | some j =>
      by_cases hj : j = ν <;> simp [replacementIndex, hj]

end
end SPLP.Window
