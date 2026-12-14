/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowPhaseTermination

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- A literal admissible replacement, retaining its pivot index. -/
def PivotStep {n : ℕ} (F G : Rows (Fin n)) (ν : Fin n) : Prop :=
  ∃ (W : Finset (Fin n)) (hν : ν ∈ W) (hm : ∀ j ∈ W, j ≤ ν),
    Admissible F W ∧ G = F.replace W ν hν hm

theorem PivotStep.source_nonpos {n : ℕ} {F G : Rows (Fin n)} {ν : Fin n}
    (h : PivotStep F G ν) : F.gamma ν ≤ 0 := by
  obtain ⟨W, hν, hm, ha, rfl⟩ := h
  exact ha.1 ν hν

theorem PivotStep.at_ge_one {n : ℕ} {F G : Rows (Fin n)} {ν : Fin n}
    (h : PivotStep F G ν) : 1 ≤ G.gamma ν := by
  obtain ⟨W, hν, hm, ha, rfl⟩ := h
  exact gamma_replace_ge_one F W ν hν hm ha.1

theorem PivotStep.below {n : ℕ} {F G : Rows (Fin n)} {ν : Fin n}
    (h : PivotStep F G ν) (j : Fin n) (hj : j < ν) : G.gamma j = F.gamma j := by
  obtain ⟨W, hν, hm, ha, rfl⟩ := h
  exact gamma_replace_below F W ν hν hm j hj

/-- Calls before the first pivot at or below r. Supports and all pivots
are actual admissible replacements, with no assumption on their tie policy. -/
inductive AbovePath {n : ℕ} (r : Fin n) : Rows (Fin n) → Rows (Fin n) → Prop
  | nil (F : Rows (Fin n)) : AbovePath r F F
  | step {F G D : Rows (Fin n)} (ν : Fin n) (hr : r < ν)
      (h : PivotStep F G ν) (tail : AbovePath r G D) : AbovePath r F D

theorem AbovePath.gamma_le {n : ℕ} {r : Fin n} {F D : Rows (Fin n)}
    (h : AbovePath r F D) (j : Fin n) (hj : j ≤ r) : D.gamma j = F.gamma j := by
  induction h with
  | nil => rfl
  | step ν hr hs tail ih => exact ih.trans (hs.below j (hj.trans_lt hr))

theorem AbovePath.toPrefix {n : ℕ} {r : Fin n} {F D : Rows (Fin n)}
    (h : AbovePath r F D) : ∃ L, PhasePrefix F D L := by
  induction h with
  | nil => exact ⟨0, PhasePrefix.nil _⟩
  | step ν hr hs tail ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨W, hν, hm, ha, rfl⟩ := hs
    exact ⟨L + 1, PhasePrefix.step _ W ν hν hm ha hL⟩

/-- The initial gamma e_0, expressed without choosing an entry-row shape. -/
def NaturalGamma {n : ℕ} (F : Rows (Fin n)) : Prop :=
  ∀ i, F.gamma i = if i.val = 0 then 1 else 0

theorem naturalGamma_grow {n : ℕ} (F : Rows (Fin n)) : NaturalGamma F.grow := by
  intro i
  rw [gamma_grow]
  simp

theorem AbovePath.first_effective_zero {n : ℕ} {r : Fin n} {F D : Rows (Fin n)}
    (h : AbovePath r F D) (hF : NaturalGamma F) (hr : r.val ≠ 0) : D.gamma r = 0 := by
  rw [h.gamma_le r le_rfl, hF r, if_neg hr]

/-- At a first counting effective coin, the marked coordinate becomes at
least one; all lower coordinates still have their initial e_0 values. -/
theorem first_counting_pivot {n : ℕ} {r : Fin n} {F D G : Rows (Fin n)}
    (h : AbovePath r F D) (hF : NaturalGamma F) (hr : r.val ≠ 0)
    (hs : PivotStep D G r) :
    D.gamma r = 0 ∧ 1 ≤ G.gamma r ∧
      ∀ j < r, G.gamma j = if j.val = 0 then 1 else 0 := by
  refine ⟨h.first_effective_zero hF hr, hs.at_ge_one, ?_⟩
  intro j hj
  rw [hs.below j hj, h.gamma_le j hj.le, hF j]

/-- Every complete phase reaches its first call at or below a given
coordinate, with growth counted as an exit. The actual suffix is retained. -/
theorem Phase.first_at_most {n : ℕ} {F D : Rows (Fin n)} {L : ℕ}
    (h : Phase F D L) (r : Fin n) :
    ∃ E, AbovePath r F E ∧ ((E = D ∧ Admissible E ∅) ∨
      ∃ G ν M, ν ≤ r ∧ PivotStep E G ν ∧ Phase G D M) := by
  induction h with
  | done F ha => exact ⟨F, AbovePath.nil _, Or.inl ⟨rfl, ha⟩⟩
  | @step F W ν hν hm ha D L tail ih =>
    have hs : PivotStep F (F.replace W ν hν hm) ν := ⟨W, hν, hm, ha, rfl⟩
    by_cases hr : r < ν
    · obtain ⟨E, hp, he⟩ := ih
      exact ⟨E, AbovePath.step ν hr hs hp, he⟩
    · exact ⟨F, AbovePath.nil _, Or.inr ⟨_, ν, L, le_of_not_gt hr, hs, tail⟩⟩

/-- Once a record pivot has counted, the next effective exit is strictly
lower, or growth. This separates the opportunities charged to record pivots. -/
theorem Phase.first_below_of_positive {n : ℕ} {F D : Rows (Fin n)} {L : ℕ}
    (h : Phase F D L) (r : Fin n) (hp : 0 < F.gamma r) :
    ∃ E, AbovePath r F E ∧ 0 < E.gamma r ∧ ((E = D ∧ Admissible E ∅) ∨
      ∃ G ν M, ν < r ∧ PivotStep E G ν ∧ Phase G D M) := by
  obtain ⟨E, he, hexit⟩ := h.first_at_most r
  have hpos : 0 < E.gamma r := by rwa [he.gamma_le r le_rfl]
  refine ⟨E, he, hpos, ?_⟩
  rcases hexit with hend | ⟨G, ν, M, hν, hs, ht⟩
  · exact Or.inl hend
  · have hne : ν ≠ r := by
      intro hh
      subst ν
      exact (not_le_of_gt hpos) hs.source_nonpos
    exact Or.inr ⟨G, ν, M, lt_of_le_of_ne hν hne, hs, ht⟩

end
end SPLP.Window
