/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowCoordinateTransport

namespace SPLP.Window
noncomputable section
open scoped Classical

/-- Move the final prefix coordinate to the first window coordinate. -/
def growthEquiv (q n : ℕ) : Fin (q + 1) ⊕ Fin n ≃ Fin q ⊕ Fin (n + 1) where
  toFun
    | Sum.inl i => Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) i
    | Sum.inr j => Sum.inr j.succ
  invFun
    | Sum.inl j => Sum.inl j.castSucc
    | Sum.inr i => Fin.cases (Sum.inl (Fin.last q)) (fun j => Sum.inr j) i
  left_inv i := by
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · simp
  right_inv i := by
    rcases i with i | i
    · simp
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp

def growthMap (q n : ℕ) := coordinateMap (growthEquiv q n)

@[simp] theorem growthMap_prefix (q n : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1) ⊕ Fin n)) (i : Fin q) :
    growthMap q n x (Sum.inl i) = x (Sum.inl i.castSucc) := rfl

@[simp] theorem growthMap_zero (q n : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1) ⊕ Fin n)) :
    growthMap q n x (Sum.inr 0) = x (Sum.inl (Fin.last q)) := rfl

@[simp] theorem growthMap_succ (q n : ℕ) (x : EuclideanSpace ℝ (Fin (q + 1) ⊕ Fin n)) (i : Fin n) :
    growthMap q n x (Sum.inr i.succ) = x (Sum.inr i) := rfl

def Rows.grow {n : ℕ} (F : Rows (Fin n)) : Rows (Fin (n + 1)) where
  row := Fin.cases {0} (fun j => insert 0 ((F.row j).image Fin.succ))
  diagonal j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [F.diagonal]
  lower j r hr := by
    revert r
    refine Fin.cases ?_ (fun j => ?_) j
    · intro r hr
      simpa using hr
    · intro r
      refine Fin.cases ?_ (fun r => ?_) r
      · intro _
        exact Fin.zero_le _
      · intro hr
        have hr' : r ∈ F.row j := by simpa using hr
        exact Fin.succ_le_succ_iff.mpr (F.lower j r hr')

@[simp] theorem grow_row_zero {n : ℕ} (F : Rows (Fin n)) : F.grow.row 0 = {0} := rfl
@[simp] theorem grow_row_succ {n : ℕ} (F : Rows (Fin n)) (j : Fin n) :
    F.grow.row j.succ = insert 0 ((F.row j).image Fin.succ) := rfl

theorem growth_anchor (q n : ℕ) :
    growthMap q n (anchor : EuclideanSpace ℝ (Fin (q + 1) ⊕ Fin n)) = anchor := by
  ext i
  rcases i with i | i
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem growth_column (c : ℝ) (q n : ℕ) (F : Rows (Fin n)) (j : Option (Fin n)) :
    growthMap q n (enlargedColumns (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅ j) =
      column (prefixWidths c q) (windowWidths c q (n + 1)) F.grow ((finSuccEquiv n).symm j) := by
  cases j with
  | none =>
    ext i
    rcases i with i | i
    · simp [enlargedColumns, column, enteringColumn, prefixWidths, windowWidths]
    · refine Fin.cases ?_ (fun r => ?_) i
      · simp [enlargedColumns, column, enteringColumn, prefixWidths, windowWidths]
      · simp [enlargedColumns, column, enteringColumn, prefixWidths, windowWidths]
  | some j =>
    ext i
    rcases i with i | i
    · simp [enlargedColumns, column, prefixWidths, windowWidths]
    · refine Fin.cases ?_ (fun r => ?_) i
      · simp [enlargedColumns, column, prefixWidths, windowWidths]
      · have hw : q + 1 + 1 + r.val = q + 1 + (r.val + 1) := by omega
        simp [enlargedColumns, column, prefixWidths, windowWidths, hw]

theorem growth_vertex (c : ℝ) (q n : ℕ) (F : Rows (Fin n)) (i : Option (Option (Fin n))) :
    growthMap q n (enlargedFamily (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅ i) =
      vertices (prefixWidths c q) (windowWidths c q (n + 1)) F.grow
        ((Equiv.optionCongr (finSuccEquiv n).symm) i) := by
  cases i with
  | none => exact growth_anchor q n
  | some j =>
    change growthMap q n (anchor - enlargedColumns _ _ F ∅ j) = anchor - column _ _ F.grow _
    rw [map_sub, growth_anchor, growth_column]

theorem growth_family (c : ℝ) (q n : ℕ) (F : Rows (Fin n)) :
    growthMap q n '' Set.range (enlargedFamily (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅) =
      Set.range (vertices (prefixWidths c q) (windowWidths c q (n + 1)) F.grow) := by
  rw [← Set.range_comp]
  have he : growthMap q n ∘ enlargedFamily (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅ =
      vertices (prefixWidths c q) (windowWidths c q (n + 1)) F.grow ∘
        (Equiv.optionCongr (finSuccEquiv n).symm) := funext (growth_vertex c q n F)
  rw [he]
  rw [Set.range_comp, (Equiv.optionCongr (finSuccEquiv n).symm).surjective.range_eq, Set.image_univ]

end
end SPLP.Window
