/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGrowthPoint

namespace SPLP.Window
noncomputable section
open scoped Classical

def fixedEquiv (q n k : ℕ) (hk : q + n = k) : Fin q ⊕ Fin n ≃ Fin k :=
  finSumFinEquiv.trans (finCongr hk)

def fixedCoordinates (q n k : ℕ) (hk : q + n = k) := coordinateMap (fixedEquiv q n k hk)

theorem growth_fixed_equiv (q n k : ℕ) (ho : (q + 1) + n = k) (hn : q + (n + 1) = k) :
    (growthEquiv q n).trans (fixedEquiv q (n + 1) k hn) = fixedEquiv (q + 1) n k ho := by
  ext i
  rcases i with i | i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [growthEquiv, fixedEquiv]
    · simp [growthEquiv, fixedEquiv]
  · simp [growthEquiv, fixedEquiv] <;> omega

theorem growth_fixed_coordinates (q n k : ℕ) (ho : (q + 1) + n = k) (hn : q + (n + 1) = k)
    (x : EuclideanSpace ℝ (Fin (q + 1) ⊕ Fin n)) :
    fixedCoordinates q (n + 1) k hn (growthMap q n x) = fixedCoordinates (q + 1) n k ho x := by
  have he := growth_fixed_equiv q n k ho hn
  have hh : fixedCoordinates q (n + 1) k hn (growthMap q n x) =
      coordinateMap ((growthEquiv q n).trans (fixedEquiv q (n + 1) k hn)) x := rfl
  rw [hh, he]
  rfl

theorem exponential_growth_fixed_point {c : ℝ} (hc : 10 ≤ c) (q n k : ℕ)
    (ho : (q + 1) + n = k) (hn : q + (n + 1) = k) (F : Rows (Fin n)) :
    fixedCoordinates (q + 1) n k ho
      (enlargedPoint (prefixWidths c (q + 1)) (windowWidths c (q + 1) n) F ∅) =
    fixedCoordinates q (n + 1) k hn
      (point (prefixWidths c q) (windowWidths c q (n + 1)) F.grow) := by
  rw [← growth_fixed_coordinates q n k ho hn, exponential_growth_point hc q n F]

def Rows.empty : Rows (Fin 0) where
  row j := Fin.elim0 j
  diagonal j := Fin.elim0 j
  lower j r hr := Fin.elim0 j

theorem initial_point (c : ℝ) (k : ℕ) :
    point (prefixWidths c k) (windowWidths c k 0) Rows.empty = anchor := by
  simp [point, Residual.point]

theorem initial_vertices (c : ℝ) (k : ℕ) :
    Set.range (vertices (prefixWidths c k) (windowWidths c k 0) Rows.empty) = {anchor} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => rfl
    | some j => exact Fin.elim0 j
  · intro hy
    exact ⟨none, (Set.mem_singleton_iff.mp hy).symm⟩

theorem initial_fixed_point (c : ℝ) (k : ℕ) :
    fixedCoordinates k 0 k (Nat.add_zero k)
      (point (prefixWidths c k) (windowWidths c k 0) Rows.empty) =
        cubeVertex (fun i : Fin k => Counter.width c (i.val + 1)) ∅ := by
  rw [initial_point]
  ext i
  simp [fixedCoordinates, coordinateMap_apply, anchor, cubeVertex]

end
end SPLP.Window
