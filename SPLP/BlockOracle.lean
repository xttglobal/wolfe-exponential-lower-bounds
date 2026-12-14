/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockGreedy

/-! Block oracle signs and the complete tie condition, including degenerate
segments allowed by the non-strict submodularity hypothesis. -/

namespace SPLP.Block
noncomputable section
variable {ι : Type} [Fintype ι]

def coordinates (σ : ι → ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => x (.inl j) - σ j / 2)

@[simp] theorem coordinates_embedding (σ : ι → ℝ) (s : EuclideanSpace ℝ ι) :
    coordinates σ (embedding σ s) = s := by
  ext j
  change s j + σ j / 2 - σ j / 2 = s j
  ring

omit [Fintype ι] in
theorem price_difference (σ : ι → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (hy : ∀ j, y (.inl j) + y (.inr j) = σ j) (j : ι) :
    y (.inl j) - y (.inr j) = 2 * coordinates σ y j := by
  have hj := hy j
  change y (.inl j) - y (.inr j) = 2 * (y (.inl j) - σ j / 2)
  linarith

/-- Difference of the objective values at the two block endpoints. -/
def endpointGap (A B σ : ι → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) : ℝ :=
  (A j * y (.inl j) + (σ j - A j) * y (.inr j)) -
    ((σ j - B j) * y (.inl j) + B j * y (.inr j))

omit [Fintype ι] in
theorem endpointGap_eq (A B σ : ι → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) :
    endpointGap A B σ y j = (A j + B j - σ j) * (y (.inl j) - y (.inr j)) := by
  unfold endpointGap
  ring

omit [Fintype ι] in
/-- General ambient tie condition, valid even for a singleton block. -/
theorem endpoints_tie_iff (A B σ : ι → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) :
    endpointGap A B σ y j = 0 ↔ A j + B j = σ j ∨ y (.inl j) = y (.inr j) := by
  rw [endpointGap_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

omit [Fintype ι] in
/-- In block coordinates the width-zero case must be retained. -/
theorem endpoints_tie_iff_coordinate (A B σ : ι → ℝ) (y : EuclideanSpace ℝ (ι ⊕ ι))
    (hy : ∀ j, y (.inl j) + y (.inr j) = σ j) (j : ι) :
    endpointGap A B σ y j = 0 ↔
      (σ j / 2 - B j = A j - σ j / 2) ∨ coordinates σ y j = 0 := by
  rw [endpointGap_eq, price_difference σ y hy, mul_eq_zero, mul_eq_zero]
  have hwidth : A j + B j - σ j = 0 ↔ σ j / 2 - B j = A j - σ j / 2 := by
    constructor <;> intro h <;> linarith
  simp only [hwidth, OfNat.ofNat_ne_zero, false_or]

/-- A rational counterexample to the old unqualified tie equivalence. The
block is normalized and submodular, and its base consists of `(2,0)`. -/
theorem degenerate_tie_counterexample :
    let A : Fin 1 → ℝ := fun _ => 2
    let B : Fin 1 → ℝ := fun _ => 0
    let σ : Fin 1 → ℝ := fun _ => 2
    let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := embedding σ (WithLp.toLp 2 (fun _ => 1))
    (∀ j, σ j ≤ A j + B j) ∧ y ∈ SPLP.basePolytope (setFunction A B σ) ∧
      endpointGap A B σ y 0 = 0 ∧ coordinates σ y 0 = 1 := by
  dsimp
  refine ⟨by intro j; norm_num, ?_, ?_, ?_⟩
  · rw [mem_basePolytope_iff]
    intro j
    norm_num
  · simp [endpointGap]
  · rw [coordinates_embedding]

end
end SPLP.Block
