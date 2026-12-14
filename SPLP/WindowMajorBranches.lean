/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowMajorInterface

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Exact replacement result for every legal major cycle, independent of
the algorithm's internal labels, projections and deletion choices. -/
theorem exponential_major_replace_iff {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hW : gammaSum F W ≤ 0) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν)
    (o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n))
    (ho : o (point (prefixWidths c q) (windowWidths c q n) F) =
      anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) W)
    (C' : Set (EuclideanSpace ℝ (Fin q ⊕ Fin n))) (y' : EuclideanSpace ℝ (Fin q ⊕ Fin n)) (m : ℕ) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    WolfeMajorCycle o (Set.range (vertices d e F)) (point d e F) C' y' m ↔
      m = 2 ∧ C' = Set.range (vertices d e (F.replace W ν hν hmax)) ∧
        y' = point d e (F.replace W ν hν hmax) := by
  have hi := exponential_major_iff_minor hc hq n F W hW o ho C' y' m
  dsimp only at hi ⊢
  rw [hi]
  have h := exponential_minor_replace hc hq n F W ν hW hν hmax
  constructor
  · rintro ⟨B, u, hrun, hC, hy⟩
    obtain ⟨hB, hm, hp⟩ := h.2 B u m hrun
    refine ⟨hm, ?_, hy.symm.trans hp⟩
    rw [← hC, hB, replacement_survivor_set]
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨u, hrun, hy⟩ := h.1
    exact ⟨_, u, hrun, replacement_survivor_set _ _ F W ν hν hmax, hy⟩

theorem exponential_major_grow_iff {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n))
    (o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n))
    (ho : o (point (prefixWidths c q) (windowWidths c q n) F) =
      anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) ∅)
    (C' : Set (EuclideanSpace ℝ (Fin q ⊕ Fin n))) (y' : EuclideanSpace ℝ (Fin q ⊕ Fin n)) (m : ℕ) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    WolfeMajorCycle o (Set.range (vertices d e F)) (point d e F) C' y' m ↔
      m = 1 ∧ C' = Set.range (enlargedFamily d e F ∅) ∧ y' = enlargedPoint d e F ∅ := by
  have hi := exponential_major_iff_minor hc hq n F ∅ (by simp [gammaSum]) o ho C' y' m
  dsimp only at hi ⊢
  rw [hi]
  have h := exponential_minor_grow hc hq n F
  constructor
  · rintro ⟨B, u, hrun, hC, hy⟩
    obtain ⟨hB, hm, hp⟩ := h.2 B u m hrun
    refine ⟨hm, ?_, hy.symm.trans hp⟩
    rw [← hC, hB, maintainedSet_univ]
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨u, hrun, hy⟩ := h.1
    exact ⟨_, u, hrun, maintainedSet_univ _, hy⟩

/-- Both transition branches, with actual existence and universal output
characterization, for every full-box oracle including arbitrary ties. -/
theorem exponential_major_classification {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n))
    {o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n)}
    (ho : IsVertexLinopt (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))) o) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    ∃ W : Finset (Fin n),
      o (point d e F) = anchor - enteringColumn d e W ∧ gammaSum F W ≤ 0 ∧
      (∀ i ∈ W, F.gamma i ≤ 0) ∧ (∀ i, F.gamma i < 0 → i ∈ W) ∧
      ((W = ∅ ∧ ∀ C' y' m,
        WolfeMajorCycle o (Set.range (vertices d e F)) (point d e F) C' y' m ↔
          m = 1 ∧ C' = Set.range (enlargedFamily d e F ∅) ∧ y' = enlargedPoint d e F ∅) ∨
       ∃ (ν : Fin n) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν),
         ∀ C' y' m,
         WolfeMajorCycle o (Set.range (vertices d e F)) (point d e F) C' y' m ↔
           m = 2 ∧ C' = Set.range (vertices d e (F.replace W ν hν hmax)) ∧
             y' = point d e (F.replace W ν hν hmax)) := by
  obtain ⟨W, henter, hW, hin, hneg⟩ := exponential_oracle_support hc hq n F ho
  refine ⟨W, henter, hW, hin, hneg, ?_⟩
  by_cases hzero : W = ∅
  · subst W
    exact Or.inl ⟨rfl, exponential_major_grow_iff hc hq n F o henter⟩
  · have hne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hzero
    let ν := W.max' hne
    have hν : ν ∈ W := Finset.max'_mem W hne
    have hmax : ∀ j ∈ W, j ≤ ν := fun j hj => Finset.le_max' W j hj
    exact Or.inr ⟨ν, hν, hmax, exponential_major_replace_iff hc hq n F W ν hW hν hmax o henter⟩

end
end SPLP.Window
