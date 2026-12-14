/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WindowRatioComparison

namespace SPLP
noncomputable section
open scoped Classical

/-- Cross-product inequalities specify the entire unique boundary event,
including coordinates whose initial weight is zero. -/
theorem strict_cross_ratio_step {κ : Type} [Fintype κ] (w z : κ → ℝ) (ν : κ)
    (hw : 0 < w ν) (hz : z ν < 0)
    (hc : ∀ i, i ≠ ν → w i * z ν < w ν * z i) :
    let θ := w ν / (w ν - z ν)
    0 < θ ∧ θ < 1 ∧ MaximalFeasibleStep Finset.univ w z θ ∧
    (∀ i, mixWeights w z θ i = 0 ↔ i = ν) := by
  have hd : 0 < w ν - z ν := by linarith
  have ht0 : 0 < w ν / (w ν - z ν) := div_pos hw hd
  have ht1 : w ν / (w ν - z ν) < 1 := (div_lt_one hd).mpr (by linarith)
  have he (i : κ) : mixWeights w z (w ν / (w ν - z ν)) i =
      (w ν * z i - w i * z ν) / (w ν - z ν) := by
    unfold mixWeights
    field_simp [hd.ne']
    ring
  have hzero : mixWeights w z (w ν / (w ν - z ν)) ν = 0 := by rw [he]; simp
  have hpos (i : κ) (hi : i ≠ ν) : 0 < mixWeights w z (w ν / (w ν - z ν)) i := by
    rw [he]
    exact div_pos (sub_pos.mpr (hc i hi)) hd
  refine ⟨ht0, ht1, ⟨ht0.le, ht1.le, ?_, ?_⟩, ?_⟩
  · intro i _
    by_cases hi : i = ν
    · simpa [hi, hzero]
    · exact (hpos i hi).le
  · intro t _ _ hf
    have hh := hf ν (Finset.mem_univ _)
    apply (le_div_iff₀ hd).mpr
    unfold mixWeights at hh
    nlinarith only [hh]
  · intro i
    constructor
    · intro hi
      by_contra hn
      exact (hpos i hn).ne' hi
    · rintro rfl
      exact hzero

namespace Window
variable {π : Type} [Fintype π] {n : ℕ}

def insertionWarmWeights (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n)) : Option (Option (Fin n)) → ℝ
  | none => 1 - mass d e F
  | some none => 0
  | some (some j) => coefficients d e F j

def insertionProjectedWeights (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n))
    (W : Finset (Fin n)) : Option (Option (Fin n)) → ℝ := Residual.weights (enlargedWeights d e F W)

theorem insertion_projected_anchor (d : π → ℝ) (e : Fin n → ℝ) (F : Rows (Fin n))
    (W : Finset (Fin n)) (hW : gammaSum F W ≠ 1) :
    insertionProjectedWeights d e F W none = 1 - prefixRatio d := by
  change 1 - ∑ i, enlargedWeights d e F W i = _
  rw [enlarged_weights_sum d e F W hW]

namespace SeparatedWidths
variable {d : π → ℝ} {e : Fin n → ℝ} {a ρ : ℝ} (h : SeparatedWidths d e a ρ)
include h

theorem insertion_step (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hQ : 0 < prefixSq d) (hratio : prefixRatio d < 1) (hW : gammaSum F W ≤ 0)
    (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    let w := insertionWarmWeights d e F
    let z := insertionProjectedWeights d e F W
    let θ := coefficients d e F ν / (coefficients d e F ν - oldProjectionWeights d e F W ν)
    0 < θ ∧ θ < 1 ∧ MaximalFeasibleStep Finset.univ w z θ ∧
    (∀ i, mixWeights w z θ i = 0 ↔ i = some (some ν)) := by
  apply strict_cross_ratio_step (insertionWarmWeights d e F) (insertionProjectedWeights d e F W)
    (some (some ν)) (h.coefficients_pos F ν)
    (h.old_projection_at_max_neg F W ν hQ hW hν hmax)
  intro i hi
  rcases i with _ | (_ | j)
  · have hw : 0 < insertionWarmWeights d e F none := sub_pos.mpr (h.mass_lt_one F)
    have hz : 0 < insertionProjectedWeights d e F W none := by
      rw [insertion_projected_anchor d e F W (by linarith)]
      exact sub_pos.mpr hratio
    exact (mul_neg_of_pos_of_neg hw (h.old_projection_at_max_neg F W ν hQ hW hν hmax)).trans
      (mul_pos (h.coefficients_pos F ν) hz)
  · change 0 * oldProjectionWeights d e F W ν < coefficients d e F ν * enteringWeight d e F W
    rw [zero_mul]
    exact mul_pos (h.coefficients_pos F ν) (h.enteringWeight_positive F W hQ hW)
  · exact h.old_projection_cross_lt F W ν hQ hW hν hmax j (by simpa using hi)

end SeparatedWidths

theorem exponential_prefixSq_pos {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q) :
    0 < prefixSq (prefixWidths c q) := by
  rw [prefixSq_widths]
  exact Counter.prefixWidthSq_pos (by linarith) hq

theorem exponential_prefixRatio_lt_one {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q) :
    prefixRatio (prefixWidths c q) < 1 := by
  unfold prefixRatio
  apply (div_lt_one (exponential_prefixSq_pos hc hq)).mpr
  rw [prefixSum_widths, prefixSq_widths]
  have hb := (Counter.prefix_square_bounds (by linarith : (3 : ℝ) ≤ c) (show 1 ≤ q by omega)).2.2.1
  have hp := Counter.prefixWidth_pos (by linarith : (0 : ℝ) ≤ c) hq
  nlinarith

/-- Literal window data force a unique ratio deletion under either allowed
zero-deletion convention. No ratio certificate is assumed. -/
theorem exponential_insertion_step {c : ℝ} (hc : 10 ≤ c) {q : ℕ} (hq : 0 < q)
    (n : ℕ) (F : Rows (Fin n)) (W : Finset (Fin n)) (ν : Fin n)
    (hW : gammaSum F W ≤ 0) (hν : ν ∈ W) (hmax : ∀ j ∈ W, j ≤ ν) :
    let d := prefixWidths c q
    let e := windowWidths c q n
    let w := insertionWarmWeights d e F
    let z := insertionProjectedWeights d e F W
    let θ := coefficients d e F ν / (coefficients d e F ν - oldProjectionWeights d e F W ν)
    0 < θ ∧ θ < 1 ∧ MaximalFeasibleStep Finset.univ w z θ ∧
    (∀ i, mixWeights w z θ i = 0 ↔ i = some (some ν)) := by
  exact (exponential_separated hc q n).insertion_step F W ν (exponential_prefixSq_pos hc hq)
    (exponential_prefixRatio_lt_one hc hq) hW hν hmax

end Window
end
end SPLP
