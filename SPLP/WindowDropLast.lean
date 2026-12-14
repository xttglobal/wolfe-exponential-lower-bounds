/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowGammaUpdates

namespace SPLP.Window
noncomputable section
open scoped Classical

theorem Rows.ext_rows {κ : Type} [LinearOrder κ] {F G : Rows κ}
    (h : ∀ j, F.row j = G.row j) : F = G := by
  cases F
  cases G
  congr
  exact funext h

def dropSupport {n : ℕ} (W : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.castSucc ∈ W)

@[simp] theorem mem_dropSupport {n : ℕ} (W : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ dropSupport W ↔ i.castSucc ∈ W := by simp [dropSupport]

theorem dropSupport_image {n : ℕ} (W : Finset (Fin (n + 1))) (h : Fin.last n ∉ W) :
    (dropSupport W).image Fin.castSucc = W := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [h]
  · simp

def Rows.dropLast {n : ℕ} (F : Rows (Fin (n + 1))) : Rows (Fin n) where
  row j := dropSupport (F.row j.castSucc)
  diagonal j := by simpa using F.diagonal j.castSucc
  lower j r hr := by
    have hh := F.lower j.castSucc r.castSucc (mem_dropSupport _ _ |>.mp hr)
    exact hh

theorem dropLast_row_image {n : ℕ} (F : Rows (Fin (n + 1))) (j : Fin n) :
    (F.dropLast.row j).image Fin.castSucc = F.row j.castSucc := by
  apply dropSupport_image
  intro hm
  have hh := F.lower j.castSucc (Fin.last n) hm
  have hj := j.isLt
  change n ≤ j.val at hh
  omega

theorem gamma_dropLast {n : ℕ} (F : Rows (Fin (n + 1))) (j : Fin n) :
    F.dropLast.gamma j = F.gamma j.castSucc := by
  have he : (fun i : Fin n => F.gamma i.castSucc) = F.dropLast.gamma := by
    apply Rows.gamma_unique
    intro i
    have hh := F.gamma_row i.castSucc
    rw [← dropLast_row_image F i, Finset.sum_image] at hh
    · exact hh
    · intro a _ b _ hab
      exact Fin.castSucc_inj.mp hab
  exact (congrFun he j).symm

/-- Deleting the top and adjoining a new bottom coordinate commute.
This is the structural identity used by natural-phase entry recursion. -/
theorem dropLast_grow {n : ℕ} (F : Rows (Fin (n + 1))) :
    F.grow.dropLast = F.dropLast.grow := by
  apply Rows.ext_rows
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · ext r
    simp [Rows.dropLast, dropSupport]
  · ext r
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Rows.dropLast, dropSupport, Fin.castSucc_succ]
    · simp [Rows.dropLast, dropSupport, Fin.castSucc_succ]

theorem dropLast_replace_top {n : ℕ} (F : Rows (Fin (n + 1))) (W : Finset (Fin (n + 1)))
    (hν : Fin.last n ∈ W) (hmax : ∀ j ∈ W, j ≤ Fin.last n) :
    (F.replace W (Fin.last n) hν hmax).dropLast = F.dropLast := by
  apply Rows.ext_rows
  intro j
  simp [Rows.dropLast, Rows.replace]

theorem dropLast_replace_lower {n : ℕ} (F : Rows (Fin (n + 1)))
    (W : Finset (Fin (n + 1))) (ν : Fin n)
    (hν : ν.castSucc ∈ W) (hmax : ∀ j ∈ W, j ≤ ν.castSucc) :
    (F.replace W ν.castSucc hν hmax).dropLast =
      F.dropLast.replace (dropSupport W) ν (by simpa using hν)
        (fun j hj => hmax j.castSucc ((mem_dropSupport W j).mp hj)) := by
  apply Rows.ext_rows
  intro j
  by_cases hj : j = ν
  · subst j
    simp [Rows.dropLast, Rows.replace]
  · simp [Rows.dropLast, Rows.replace, hj]

/-- These are exactly the sign constraints of a genuine tied-coordinate
oracle, with arbitrary choices at zeros. -/
def Admissible {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n)) : Prop :=
  (∀ j ∈ W, F.gamma j ≤ 0) ∧ (∀ j, F.gamma j < 0 → j ∈ W)

theorem admissible_dropLast {n : ℕ} {F : Rows (Fin (n + 1))} {W : Finset (Fin (n + 1))}
    (h : Admissible F W) : Admissible F.dropLast (dropSupport W) := by
  constructor
  · intro j hj
    rw [gamma_dropLast]
    exact h.1 j.castSucc ((mem_dropSupport W j).mp hj)
  · intro j hj
    apply (mem_dropSupport W j).mpr
    exact h.2 j.castSucc (by rwa [gamma_dropLast] at hj)

theorem admissible_iff_tie_support {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n)) :
    Admissible F W ↔ ∃ X, X ⊆ zeroSupport F ∧ W = negativeSupport F ∪ X :=
  tie_support_iff F W

theorem admissible_replace_positive {n : ℕ} (F : Rows (Fin n)) (W : Finset (Fin n))
    (ν : Fin n) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) (h : Admissible F W) :
    0 < (F.replace W ν hν hmax).gamma ν :=
  lt_of_lt_of_le (by norm_num) (gamma_replace_ge_one F W ν hν hmax h.1)

end
end SPLP.Window
