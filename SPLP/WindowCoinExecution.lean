/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseTermination

namespace SPLP.Window.Fresh
noncomputable section
open scoped Classical

def pivot {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (h : fixedSupport F τ ≠ ∅) : Fin n :=
  (fixedSupport F τ).max' (Finset.nonempty_iff_ne_empty.mpr h)

theorem pivot_mem {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (h : fixedSupport F τ ≠ ∅) :
    pivot F τ h ∈ fixedSupport F τ := Finset.max'_mem _ _

theorem pivot_max {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (h : fixedSupport F τ ≠ ∅) :
    ∀ j ∈ fixedSupport F τ, j ≤ pivot F τ h := fun j hj => Finset.le_max' _ j hj

def advance {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool) (h : fixedSupport F τ ≠ ∅) : Rows (Fin n) :=
  F.replace (fixedSupport F τ) (pivot F τ h) (pivot_mem F τ h) (pivot_max F τ h)

theorem advance_eq_replace {n : ℕ} (F : Rows (Fin n)) (τ : Fin n → Bool)
    (h : fixedSupport F τ ≠ ∅) (ν : Fin n) (hν : ν ∈ fixedSupport F τ)
    (hm : ∀ j ∈ fixedSupport F τ, j ≤ ν) :
    advance F τ h = F.replace (fixedSupport F τ) ν hν hm := by
  have he : ν = pivot F τ h := le_antisymm (pivot_max F τ h ν hν) (hm _ (pivot_mem F τ h))
  subst ν
  rfl

/-- Exact call-by-call execution of a supplied coin tape. The final empty
support costs one call; the remaining tape is deliberately unused. -/
inductive Execution {n : ℕ} : Rows (Fin n) → List (Fin n → Bool) → Rows (Fin n) → List (Fin n) → Prop
  | stop (F : Rows (Fin n)) (τ : Fin n → Bool) (rest : List (Fin n → Bool))
      (h : fixedSupport F τ = ∅) : Execution F (τ :: rest) F []
  | step (F : Rows (Fin n)) (τ : Fin n → Bool) (rest : List (Fin n → Bool))
      (h : fixedSupport F τ ≠ ∅) {D : Rows (Fin n)} {ps : List (Fin n)}
      (tail : Execution (advance F τ h) rest D ps) :
      Execution F (τ :: rest) D (pivot F τ h :: ps)

theorem Execution.toPhase {n : ℕ} {F D : Rows (Fin n)} {tape : List (Fin n → Bool)}
    {ps : List (Fin n)} (h : Execution F tape D ps) : Phase F D (ps.length + 1) := by
  induction h with
  | stop F τ rest he =>
    exact Phase.done F (by simpa only [he] using fixedSupport_admissible F τ)
  | step F τ rest he tail ih =>
    exact Phase.step F _ _ (pivot_mem F τ he) (pivot_max F τ he) (fixedSupport_admissible F τ) ih

theorem Execution.calls_le_tape {n : ℕ} {F D : Rows (Fin n)} {tape : List (Fin n → Bool)}
    {ps : List (Fin n)} (h : Execution F tape D ps) : ps.length + 1 ≤ tape.length := by
  induction h with
  | stop => simp
  | step F τ rest he tail ih => simpa only [List.length_cons] using Nat.add_le_add_right ih 1

theorem Execution.append {n : ℕ} {F D : Rows (Fin n)} {tape : List (Fin n → Bool)}
    {ps : List (Fin n)} (h : Execution F tape D ps) (extra : List (Fin n → Bool)) :
    Execution F (tape ++ extra) D ps := by
  induction h with
  | stop F τ rest he => exact Execution.stop F τ (rest ++ extra) he
  | step F τ rest he tail ih => exact Execution.step F τ (rest ++ extra) he ih

end
end SPLP.Window.Fresh
