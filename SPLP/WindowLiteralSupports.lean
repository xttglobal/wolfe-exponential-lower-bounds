/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowTermination

namespace SPLP.Window
noncomputable section
open scoped Classical

def windowIndex (q n k : ℕ) (hk : q + n = k) (j : Fin n) : Fin k :=
  fixedEquiv q n k hk (Sum.inr j)

def prefixIndices (q n k : ℕ) (hk : q + n = k) : Finset (Fin k) :=
  Finset.univ.image (fun i : Fin q => fixedEquiv q n k hk (Sum.inl i))

def windowIndices (q n k : ℕ) (hk : q + n = k) (W : Finset (Fin n)) : Finset (Fin k) :=
  W.image (windowIndex q n k hk)

def fullSupport (q n k : ℕ) (hk : q + n = k) (W : Finset (Fin n)) : Finset (Fin k) :=
  (enteringSupport W).image (fixedEquiv q n k hk)

theorem windowIndex_val (q n k : ℕ) (hk : q + n = k) (j : Fin n) :
    (windowIndex q n k hk j).val = q + j.val := by simp [windowIndex, fixedEquiv]

theorem prefixIndices_mem (q n k : ℕ) (hk : q + n = k) (i : Fin k) :
    i ∈ prefixIndices q n k hk ↔ i.val < q := by
  constructor
  · rintro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simpa [fixedEquiv] using j.isLt
  · intro hi
    refine Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp [fixedEquiv]

theorem fullSupport_split (q n k : ℕ) (hk : q + n = k) (W : Finset (Fin n)) :
    fullSupport q n k hk W = prefixIndices q n k hk ∪ windowIndices q n k hk W := by
  ext i
  constructor
  · rintro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    cases j with
    | inl j => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    | inr j =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, by simpa [enteringSupport] using hj, rfl⟩)
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨Sum.inl j, by simp [enteringSupport], rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨Sum.inr j, by simpa [enteringSupport] using hj, rfl⟩

theorem row_indices (q n k : ℕ) (hk : q + n = k) (F : Rows (Fin n)) (j : Fin n) :
    windowIndex q n k hk j ∈ windowIndices q n k hk (F.row j) ∧
    ∀ i ∈ windowIndices q n k hk (F.row j), q ≤ i.val ∧ i.val ≤ q + j.val := by
  refine ⟨Finset.mem_image.mpr ⟨j, F.diagonal j, rfl⟩, ?_⟩
  intro i hi
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  rw [windowIndex_val]
  have hh := F.lower j r hr
  constructor <;> omega

theorem fixed_entering_vertex (c : ℝ) (q n k : ℕ) (hk : q + n = k) (W : Finset (Fin n)) :
    fixedCoordinates q n k hk
      (anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) W) =
        boxVertices c k (fullSupport q n k hk W) := by
  rw [← cube_entering]
  exact fixed_cube_vertex c q n k hk _

theorem fixed_anchor_vertex (c : ℝ) (q n k : ℕ) (hk : q + n = k) :
    fixedCoordinates q n k hk anchor = boxVertices c k ∅ := by
  ext i
  simp [fixedCoordinates, coordinateMap_apply, anchor, boxVertices, cubeVertex]

theorem fixed_row_vertex (c : ℝ) (q n k : ℕ) (hk : q + n = k) (F : Rows (Fin n)) (j : Fin n) :
    fixedCoordinates q n k hk (vertices (prefixWidths c q) (windowWidths c q n) F (some j)) =
      boxVertices c k (fullSupport q n k hk (F.row j)) := by
  exact fixed_entering_vertex c q n k hk (F.row j)

/-- The exact printed corral, with original indices 0,...,k-1. The printed
parameter p equals q+1 and every printed coordinate is one larger. -/
theorem fixed_corral_literal (c : ℝ) (q n k : ℕ) (hk : q + n = k) (F : Rows (Fin n)) :
    fixedCoordinates q n k hk '' Set.range (vertices (prefixWidths c q) (windowWidths c q n) F) =
      {boxVertices c k ∅} ∪ Set.range (fun j => boxVertices c k (fullSupport q n k hk (F.row j))) := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    cases j with
    | none => exact Or.inl (fixed_anchor_vertex c q n k hk)
    | some j => exact Or.inr ⟨j, (fixed_row_vertex c q n k hk F j).symm⟩
  · rintro (hy | ⟨j, rfl⟩)
    · exact ⟨_, ⟨none, rfl⟩, (fixed_anchor_vertex c q n k hk).trans (Set.mem_singleton_iff.mp hy).symm⟩
    · exact ⟨_, ⟨some j, rfl⟩, fixed_row_vertex c q n k hk F j⟩

def negativeSupport {n : ℕ} (F : Rows (Fin n)) : Finset (Fin n) := Finset.univ.filter (fun i => F.gamma i < 0)
def zeroSupport {n : ℕ} (F : Rows (Fin n)) : Finset (Fin n) := Finset.univ.filter (fun i => F.gamma i = 0)

theorem tie_support_iff {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n)) :
    ((∀ i ∈ W, F.gamma i ≤ 0) ∧ (∀ i, F.gamma i < 0 → i ∈ W)) ↔
      ∃ X ⊆ zeroSupport F, W = negativeSupport F ∪ X := by
  constructor
  · rintro ⟨hin, hneg⟩
    refine ⟨W.filter (fun i => F.gamma i = 0), ?_, ?_⟩
    · intro i hi
      simpa [zeroSupport] using (Finset.mem_filter.mp hi).2
    · ext i
      simp only [negativeSupport, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        rcases lt_or_eq_of_le (hin i hi) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hi, h⟩
      · rintro (hi | ⟨hi, _⟩)
        · exact hneg i hi
        · exact hi
  · rintro ⟨X, hX, rfl⟩
    constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (show F.gamma i < 0 by simpa [negativeSupport] using hi).le
      · exact (show F.gamma i = 0 by simpa [zeroSupport] using hX hi).le
    · intro i hi
      exact Finset.mem_union_left _ (by simpa [negativeSupport] using hi)

/-- Every subset of tied coordinates really is an oracle minimizer. -/
theorem tie_support_optimal {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (X : Finset (Fin n)) (hX : X ⊆ zeroSupport F) :
    ∀ T, inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n))
        (enteringSupport (negativeSupport F ∪ X))) (point (prefixWidths c q) (windowWidths c q n) F) ≤
      inner ℝ (cubeVertex (Sum.elim (prefixWidths c q) (windowWidths c q n)) T)
        (point (prefixWidths c q) (windowWidths c q n) F) := by
  have h := (tie_support_iff F _).mpr ⟨X, hX, rfl⟩
  apply (exponential_optimal_support_iff hc hq n F _).mpr
  refine ⟨fun i => by simp [enteringSupport], ?_, ?_⟩
  · intro i hi
    exact h.1 i (by simpa [enteringSupport] using hi)
  · intro i hi
    by_contra hn
    exact hi (by simpa [enteringSupport] using h.2 i (lt_of_not_ge hn))

end
end SPLP.Window
