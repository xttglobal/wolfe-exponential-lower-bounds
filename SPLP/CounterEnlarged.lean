/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CounterCorralValidity

namespace SPLP

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inserting a strictly improving point into a stationary affine-independent
family preserves affine independence. The strict inequality rules out even
affine dependence, not only equality with one of the existing vertices. -/
theorem affineIndependent_insert_improving {ι : Type} [Fintype ι]
    {p : ι → E} {y v : E} (hp : AffineIndependent ℝ p)
    (hstationary : ∀ i, inner ℝ (p i) y = ‖y‖ ^ 2)
    (hv : inner ℝ v y < ‖y‖ ^ 2) :
    AffineIndependent ℝ (fun i : Option ι => i.elim v p) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hs hvec i
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hvec
  have hs' : w none + ∑ j, w (some j) = 0 := by simpa [Fintype.sum_option] using hs
  have hi := congrArg (fun z => inner ℝ z y) hvec
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, inner_add_left,
    real_inner_smul_left, sum_inner, inner_zero_left, hstationary] at hi
  rw [← Finset.sum_mul] at hi
  have hw0 : w none = 0 := by
    have heq : w none * (inner ℝ v y - ‖y‖ ^ 2) = 0 := by nlinarith [hi, hs']
    exact (mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hv.ne)
  have hsum : ∑ j, w (some j) = 0 := by simpa [hw0] using hs'
  have hcomb : ∑ j, w (some j) • p j = 0 := by
    simpa [Fintype.sum_option, hw0] using hvec
  cases i with
  | none => exact hw0
  | some j => exact hp.eq_zero_of_sum_eq_zero hsum hcomb j (Finset.mem_univ _)

namespace Counter
noncomputable section

def enlargedVertices (c : ℝ) (b m : ℕ) :
    Option (Option {j : Fin (b + 1) // j ∈ corralIndices b m}) →
      EuclideanSpace ℝ (Fin (b + 1)) :=
  fun i => i.elim (vertex (widths c b) (entering b m)) (activeCorralVertices c b m)

theorem entering_notMem_affineSpan {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    vertex (widths c b) (entering b m) ∉ affineSpan ℝ (corralSet c b m) := by
  intro h
  rw [corralSet, ← activeCorral_range c hm] at h
  have hs := closedPoint_affine_inner hc hm _ h
  have hi := closedPoint_improving hc hm
  rw [closedPoint_oracle hc hm, hs] at hi
  exact lt_irrefl _ hi

theorem enlarged_affineIndependent {c : ℝ} (hc : 3 ≤ c) {b m : ℕ} (hm : m < 2 ^ b) :
    AffineIndependent ℝ (enlargedVertices c b m) := by
  apply affineIndependent_insert_improving (y := closedPoint c b m)
    (activeCorral_affineIndependent (by linarith) b m)
  · intro i
    exact closedPoint_affine_inner hc hm _ (mem_affineSpan ℝ (Set.mem_range_self i))
  · simpa only [closedPoint_oracle hc hm] using closedPoint_improving hc hm

end
end Counter
end SPLP
