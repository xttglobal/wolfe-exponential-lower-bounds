/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.DirectSumBase
import SPLP.BlockVertices

namespace SPLP
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness over every feasible point, not just over a supplied vertex list. -/
structure UniqueLinearMinimum (C : Set E) (price w : E) : Prop where
  mem : w ∈ C
  minimum : ∀ v ∈ C, inner ℝ w price ≤ inner ℝ v price
  unique : ∀ v ∈ C, inner ℝ v price = inner ℝ w price → v = w

theorem UniqueLinearMinimum.extreme {C : Set E} {price w : E}
    (h : UniqueLinearMinimum C price w) : w ∈ C.extremePoints ℝ := by
  refine ⟨h.mem, ?_⟩
  rintro x hx z hz ⟨a, b, ha, hb, hab, he⟩
  apply h.unique x hx
  apply le_antisymm _ (h.minimum x hx)
  have he' : a * inner ℝ x price + b * inner ℝ z price = inner ℝ w price := by
    simpa only [inner_add_left, real_inner_smul_left] using congrArg (fun q => inner ℝ q price) he
  have hab' : a * inner ℝ w price + b * inner ℝ w price = inner ℝ w price := by
    rw [← add_mul, hab, one_mul]
  by_contra hn
  have hp := mul_pos ha (sub_pos.mpr (lt_of_not_ge hn))
  have hq := mul_nonneg hb.le (sub_nonneg.mpr (h.minimum z hz))
  nlinarith

/-- Equal-priced distinct feasible points force a unique optimum to be a
third extreme point beating both strictly. No polytope enumeration is needed. -/
theorem UniqueLinearMinimum.third_vertex {C : Set E} {price w X Y : E}
    (h : UniqueLinearMinimum C price w) (hX : X ∈ C) (hY : Y ∈ C)
    (hne : X ≠ Y) (htie : inner ℝ X price = inner ℝ Y price) :
    w ∈ C.extremePoints ℝ ∧ inner ℝ w price < inner ℝ X price ∧
      inner ℝ w price < inner ℝ Y price := by
  have hs : inner ℝ w price < inner ℝ X price := by
    by_contra hn
    have he : inner ℝ X price = inner ℝ w price :=
      le_antisymm (le_of_not_gt hn) (h.minimum X hX)
    exact hne ((h.unique X hX he).trans (h.unique Y hY (htie.symm.trans he)).symm)
  exact ⟨h.extreme, hs, htie ▸ hs⟩

namespace DirectSum
open scoped Classical
variable {ι : Type} {α : ι → Type} [Fintype ι] [∀ t, Fintype (α t)]

/-- Replacing a single block is feasible on the literal direct-sum base.
Therefore global linear minimization and uniqueness descend to that block. -/
theorem uniqueMinimum_restrict (f : ∀ t, Finset (α t) → ℝ) (h0 : ∀ t, f t ∅ = 0)
    {price w : EuclideanSpace ℝ (Sigma α)}
    (h : UniqueLinearMinimum (basePolytope (setFunction f)) price w) (t : ι) :
    UniqueLinearMinimum (basePolytope (f t)) (restrict price t) (restrict w t) := by
  refine ⟨(base_iff f h0 w).mp h.mem t, ?_, ?_⟩
  · intro v hv
    have hp := h.minimum (replace w t v) (replace_mem f h0 h.mem t hv)
    have hi := inner_difference (replace w t v) w price t
      (fun s hst => restrict_replace_ne w t v hst)
    rw [restrict_replace_same, inner_sub_left, inner_sub_left] at hi
    linarith
  · intro v hv he
    have hi := inner_difference (replace w t v) w price t
      (fun s hst => restrict_replace_ne w t v hst)
    rw [restrict_replace_same, inner_sub_left, inner_sub_left, he, sub_self] at hi
    have hw := h.unique (replace w t v) (replace_mem f h0 h.mem t hv) (sub_eq_zero.mp hi)
    simpa only [restrict_replace_same] using congrArg (fun x => restrict x t) hw

end DirectSum
end
end SPLP
