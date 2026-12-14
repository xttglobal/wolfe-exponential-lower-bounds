/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowFixedCoordinates

namespace SPLP.Window
noncomputable section
open scoped Classical
variable {π : Type} [Fintype π] {n : ℕ}

theorem enlarged_range (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) (W : Finset (Fin n)) :
    Set.range (enlargedFamily d e F W) =
      insert (anchor - enteringColumn d e W) (Set.range (vertices d e F)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with _ | (_ | j)
    · exact Or.inr ⟨none, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨some j, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨some none, rfl⟩
    · cases i with
      | none => exact ⟨none, rfl⟩
      | some j => exact ⟨some (some j), rfl⟩

theorem exponential_entering_improving {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0) :
    inner ℝ (anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) W)
        (point (prefixWidths c q) (windowWidths c q n) F) <
      ‖point (prefixWidths c q) (windowWidths c q n) F‖ ^ 2 := by
  have h := exponential_separated hc q n
  have hs := exponential_scale_pos hc hq n F
  have hstat := Residual.point_stationarity anchor
    (column (prefixWidths c q) (windowWidths c q n) F)
    (coefficients (prefixWidths c q) (windowWidths c q n) F)
    (normal _ h.window_ne F)
  change ‖point (prefixWidths c q) (windowWidths c q n) F‖ ^ 2 =
    inner ℝ anchor (point (prefixWidths c q) (windowWidths c q n) F) at hstat
  rw [inner_sub_left, entering_column_old_point _ h.window_ne, ← hstat]
  have hp := mul_pos hs (show 0 < 1 - gammaSum F W by linarith)
  linarith

/-- The arbitrary internal labels of an actual Wolfe major cycle are forced
to reproduce the literal window correction and its warm weights. -/
theorem exponential_major_iff_minor {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (hW : gammaSum F W ≤ 0)
    (o : EuclideanSpace ℝ (Fin q ⊕ Fin n) → EuclideanSpace ℝ (Fin q ⊕ Fin n))
    (ho : o (point (prefixWidths c q) (windowWidths c q n) F) =
      anchor - enteringColumn (prefixWidths c q) (windowWidths c q n) W)
    (C' : Set (EuclideanSpace ℝ (Fin q ⊕ Fin n))) (y' : EuclideanSpace ℝ (Fin q ⊕ Fin n)) (m : ℕ) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    let p := enlargedFamily d e F W
    let w := insertionWarmWeights d e F
    WolfeMajorCycle o (Set.range (vertices d e F)) (point d e F) C' y' m ↔
      ∃ B u, MinorCorrection p Finset.univ w B u m ∧
        maintainedSet p B = C' ∧ weightedPoint p B u = y' := by
  let d := prefixWidths c q
  let e := windowWidths c q n
  let p := enlargedFamily d e F W
  let w := insertionWarmWeights d e F
  have h := exponential_separated hc q n
  have hp : AffineIndependent ℝ p :=
    enlarged_independent d h.window_ne F W (exponential_scale_pos hc hq n F) (by linarith)
  have hr : Set.range p = insert (o (point d e F)) (Set.range (vertices d e F)) := by
    rw [ho]
    exact enlarged_range d e F W
  have hs : ∑ i, w i = 1 := insertion_warm_sum d e F
  have hw : weightedPoint p Finset.univ w = point d e F := insertion_warm_combination d e F W
  have hi : p (some none) = o (point d e F) := ho.symm
  constructor
  · intro run
    obtain ⟨B, u, path, hlen, hpath, hC, hy⟩ := run.fixed_labels p hp Finset.univ w
      (by simpa only [maintainedSet_univ] using hr) hs hw
    exact ⟨B, u, hlen ▸ hpath.to_minor, hC, hy⟩
  · rintro ⟨B, u, hminor, hC, hy⟩
    refine ⟨?_, Option (Option (Fin n)), inferInstance, inferInstance, p, w, B, u,
      hr, hp, h.insertion_warm_nonneg F, hs, hw, ?_, ?_, hminor, hC, hy⟩
    · rw [ho]
      exact exponential_entering_improving hc hq n F W hW
    · intro i he
      have hi' : i = some none := hp.injective (he.trans hi.symm)
      subst i
      rfl
    · intro i he
      rcases i with _ | (_ | j)
      · exact sub_pos.mpr (h.mass_lt_one F)
      · exact (he hi).elim
      · exact h.coefficients_pos F j

end
end SPLP.Window
